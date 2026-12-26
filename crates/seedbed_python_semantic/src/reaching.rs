use std::collections::{HashMap, HashSet};

use crate::Semantic;
use crate::binding::{Binding, BindingKind};
use crate::flow::{Flow, Fork};
use crate::id::{BindingId, BranchId, GroupId, ScopeId, SymbolId};
use crate::reference::{Reaching, Reference};
use crate::scope::{Runs, ancestors};

struct Moment {
    order: usize,
    branch: BranchId,
    later: bool,
}

struct Search<'model> {
    flow: &'model Flow,
    moment: Moment,
    killed: HashSet<BranchId>,
    counted: HashSet<BranchId>,
    covered: HashMap<GroupId, usize>,
    certain: Option<BranchId>,
    unbound: bool,
    bindings: Vec<BindingId>,
}

const ENOUGH: usize = 64;

pub(crate) fn reaching(model: &Semantic, id: SymbolId, reference: &Reference) -> Reaching {
    search(model, id, reference, usize::MAX)
}

pub(crate) fn nearest(model: &Semantic, id: SymbolId, reference: &Reference) -> Reaching {
    search(model, id, reference, ENOUGH)
}

fn search(model: &Semantic, id: SymbolId, reference: &Reference, enough: usize) -> Reaching {
    let symbol = &model.symbols[id.at()];
    let mut search = Search {
        flow: &model.flow,
        moment: moment(model, reference, symbol.scope),
        killed: HashSet::new(),
        counted: HashSet::new(),
        covered: HashMap::new(),
        certain: None,
        unbound: false,
        bindings: model.remote.get(&id).cloned().unwrap_or_default(),
    };
    let after = symbol
        .bindings
        .partition_point(|id| model.binding(*id).order < search.moment.order);
    let (before, after) = symbol.bindings.split_at(after);
    for id in before.iter().rev() {
        search.earlier(*id, model.binding(*id));
        if search.certain.is_some() || search.bindings.len() >= enough {
            break;
        }
    }
    let mut unbound = search.unbound || search.certain.is_none();
    if search.bindings.len() >= enough {
        return Reaching {
            bindings: search.bindings,
            may_be_unbound: unbound,
        };
    }
    if search.moment.later {
        unbound = search.eventually(model, after, unbound);
    } else {
        unbound = search.around_the_loop(model, after, unbound);
    }
    search.bindings.sort_unstable();
    Reaching {
        bindings: search.bindings,
        may_be_unbound: unbound,
    }
}

fn moment(model: &Semantic, reference: &Reference, scope: ScopeId) -> Moment {
    let mut moment = Moment {
        order: reference.order,
        branch: reference.branch,
        later: false,
    };
    let between = ancestors(&model.scopes, reference.scope).take_while(|(id, _)| *id != scope);
    for (_, inner) in between {
        moment.branch = inner.branch;
        if inner.kind.runs() != Runs::Immediately {
            moment.later = true;
            moment.order = inner.order;
        }
    }
    moment
}

impl Search<'_> {
    fn earlier(&mut self, id: BindingId, binding: &Binding) {
        if binding.is_remote() || binding.kind == BindingKind::Declaration {
            return;
        }
        let branch = self.flow.settled(binding.branch);
        let Some(fork) = self.flow.fork(branch, self.moment.branch) else {
            return;
        };
        let looped = self.flow.region(fork.common).is_some();
        if (self.flow.excludes(&fork) && !looped) || self.is_killed(branch) {
            return;
        }
        if binding.kind.unbinds() {
            self.unbound = true;
        } else {
            self.bindings.push(id);
        }
        if !self.flow.interrupts(&fork) {
            self.kill(branch);
        }
    }

    fn is_killed(&self, branch: BranchId) -> bool {
        if self.killed.is_empty() {
            return false;
        }
        let mut next = Some(branch);
        while let Some(branch) = next {
            if self.killed.contains(&branch) {
                return true;
            }
            next = self.flow.parent(branch);
        }
        false
    }

    fn kill(&mut self, branch: BranchId) {
        let mut next = Some(branch);
        while let Some(branch) = next {
            let Some(fork) = self.flow.fork(branch, self.moment.branch) else {
                return;
            };
            if self.flow.has_run(branch, &fork) {
                self.certain = Some(branch);
                return;
            }
            next = self.covered_parent(branch, &fork);
        }
    }

    fn covered_parent(&mut self, branch: BranchId, fork: &Fork) -> Option<BranchId> {
        let first = if self.flow.hides(branch, fork) {
            self.killed.insert(branch)
        } else {
            self.counted.insert(branch)
        };
        if !first {
            return None;
        }
        let (group, arm) = self.flow.arm(branch)?;
        if !arm.covers() {
            return None;
        }
        let count = self.covered.entry(group).or_default();
        *count += 1;
        if self.flow.cover(group) != Some(*count) {
            return None;
        }
        self.flow
            .parent(branch)
            .map(|parent| self.flow.settled(parent))
    }

    fn eventually(&mut self, model: &Semantic, after: &[BindingId], unbound: bool) -> bool {
        let mut unbound = unbound;
        for id in after {
            let binding = model.binding(*id);
            if binding.is_remote() {
                continue;
            }
            let branch = self.flow.settled(binding.branch);
            let certain = self.flow.parent(branch).is_none();
            if binding.kind.unbinds() {
                unbound = true;
            } else if binding.kind.holds_a_value() {
                self.bindings.push(*id);
                unbound = unbound && !certain;
            }
        }
        unbound
    }

    fn around_the_loop(&mut self, model: &Semantic, after: &[BindingId], unbound: bool) -> bool {
        let mut unbound = unbound;
        if self.flow.region(self.moment.branch).is_none() {
            return unbound;
        }
        for id in after {
            let binding = model.binding(*id);
            if binding.is_remote() {
                continue;
            }
            let common = self.flow.fork(binding.branch, self.moment.branch);
            let region = common.and_then(|fork| self.flow.region(fork.common));
            let Some(region) = region else {
                break;
            };
            let settled_inside = self
                .certain
                .is_some_and(|certain| self.flow.encloses(region, certain));
            if settled_inside {
                continue;
            }
            if binding.kind.unbinds() {
                unbound = true;
            } else if binding.kind.holds_a_value() {
                self.bindings.push(*id);
            }
        }
        unbound
    }
}
