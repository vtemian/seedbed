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
    wants_one: bool,
    left: usize,
    is_cut: bool,
}

pub(crate) struct Within {
    pub(crate) reaching: Option<Reaching>,
    pub(crate) scanned: usize,
}

pub(crate) const ENOUGH: usize = 64;

pub(crate) fn reaching(model: &Semantic, id: SymbolId, reference: &Reference) -> Reaching {
    search(model, id, reference, usize::MAX)
}

pub(crate) fn within(model: &Semantic, id: SymbolId, reference: &Reference, most: usize) -> Within {
    let mut search = Search::new(model, id, reference);
    search.left = most;
    let unbound = search.run(model, id, usize::MAX);
    Within {
        scanned: most - search.left,
        reaching: (!search.is_cut).then_some(Reaching {
            bindings: search.bindings,
            may_be_unbound: unbound,
        }),
    }
}

pub(crate) fn nearest(model: &Semantic, id: SymbolId, reference: &Reference) -> Reaching {
    search(model, id, reference, ENOUGH)
}

pub(crate) fn reaches(model: &Semantic, id: SymbolId, reference: &Reference) -> bool {
    if model.remote.contains_key(&id) {
        return true;
    }
    let mut search = Search::new(model, id, reference);
    search.wants_one = true;
    let (before, after) = search.split(model, id);
    search.back(model, before, 1);
    if search.bindings.is_empty() {
        search.ahead(model, after, false);
    }
    !search.bindings.is_empty()
}

pub(crate) fn close(
    model: &Semantic,
    id: SymbolId,
    reference: &Reference,
    enough: usize,
) -> Vec<BindingId> {
    let mut search = Search::new(model, id, reference);
    let (before, after) = search.split(model, id);
    search.back(model, before, enough);
    if search.bindings.len() < enough {
        let after = &after[..after.len().min(enough)];
        search.ahead(model, after, false);
    }
    search
        .bindings
        .extend(model.remote.get(&id).into_iter().flatten());
    search.bindings.sort_unstable();
    search.bindings.dedup();
    search.bindings
}

fn search(model: &Semantic, id: SymbolId, reference: &Reference, enough: usize) -> Reaching {
    let mut search = Search::new(model, id, reference);
    let unbound = search.run(model, id, enough);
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

impl<'model> Search<'model> {
    fn new(model: &'model Semantic, id: SymbolId, reference: &Reference) -> Self {
        Self {
            flow: &model.flow,
            moment: moment(model, reference, model.symbol(id).scope),
            killed: HashSet::new(),
            counted: HashSet::new(),
            covered: HashMap::new(),
            certain: None,
            unbound: false,
            bindings: Vec::new(),
            wants_one: false,
            left: usize::MAX,
            is_cut: false,
        }
    }

    fn run(&mut self, model: &'model Semantic, id: SymbolId, enough: usize) -> bool {
        if let Some(remote) = model.remote.get(&id) {
            self.left = self.left.saturating_sub(remote.len());
            self.bindings.clone_from(remote);
        }
        let (before, after) = self.split(model, id);
        self.back(model, before, enough);
        let mut unbound = self.unbound || self.certain.is_none();
        if self.bindings.len() < enough {
            unbound = self.ahead(model, after, unbound);
            self.bindings.sort_unstable();
        }
        unbound
    }

    fn may_scan(&mut self) -> bool {
        self.is_cut |= self.left == 0;
        self.left = self.left.saturating_sub(1);
        !self.is_cut
    }

    fn split(
        &self,
        model: &'model Semantic,
        id: SymbolId,
    ) -> (&'model [BindingId], &'model [BindingId]) {
        let bindings = &model.symbol(id).bindings;
        let after = bindings.partition_point(|id| model.binding(*id).order < self.moment.order);
        bindings.split_at(after)
    }

    fn back(&mut self, model: &Semantic, before: &[BindingId], enough: usize) {
        for id in before.iter().rev() {
            if !self.may_scan() {
                break;
            }
            self.earlier(*id, model.binding(*id));
            if self.certain.is_some() || self.bindings.len() >= enough {
                break;
            }
        }
    }

    fn ahead(&mut self, model: &Semantic, after: &[BindingId], unbound: bool) -> bool {
        if self.moment.later {
            return self.eventually(model, after, unbound);
        }
        self.around_the_loop(model, after, unbound)
    }

    fn is_done(&self) -> bool {
        self.wants_one && !self.bindings.is_empty()
    }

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
            if self.is_done() || !self.may_scan() {
                break;
            }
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
            if self.is_done() || !self.may_scan() {
                break;
            }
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
