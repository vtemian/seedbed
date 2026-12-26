use std::collections::HashMap;

use super::Target;
use crate::id::{BindingId, NameId, ScopeId};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Slot {
    Own(ScopeId),
    Cell(ScopeId),
    Header(u32),
}

pub(super) type Key = (Slot, NameId);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Value,
    Annotation,
    Deletion { start: usize },
    HandlerEnd { restored: Option<usize> },
    Declared { target: Option<usize> },
    Synthetic,
    Builtin,
}

impl Kind {
    pub(super) fn is_unbound(self) -> bool {
        matches!(
            self,
            Self::Annotation | Self::Deletion { .. } | Self::HandlerEnd { .. }
        )
    }
}

pub(super) struct Node {
    pub(super) kind: Kind,
    pub(super) key: Key,
    pub(super) binding: Option<BindingId>,
    pub(super) previous: Option<usize>,
    pub(super) outer: Option<usize>,
    reads: [Option<usize>; 2],
    pub(super) is_declared: bool,
    pub(super) made: usize,
    lineage: usize,
    position: usize,
}

impl Node {
    pub(super) fn is_used(&self) -> bool {
        self.reads[0].is_some()
    }

    pub(super) fn is_read_besides(&self, start: usize) -> bool {
        self.reads.iter().flatten().any(|read| *read != start)
    }

    pub(super) fn target(&self) -> Target {
        match (self.kind, self.binding) {
            (Kind::Value | Kind::Annotation, Some(binding)) => Target::Binding(binding),
            (Kind::Builtin, _) => Target::Builtin,
            (
                Kind::Value
                | Kind::Annotation
                | Kind::Deletion { .. }
                | Kind::HandlerEnd { .. }
                | Kind::Declared { .. }
                | Kind::Synthetic,
                _,
            ) => Target::Implicit,
        }
    }
}

#[derive(Default)]
pub(super) struct Nodes {
    all: Vec<Node>,
    lineages: Vec<Vec<usize>>,
    current: HashMap<Key, usize>,
    pub(super) time: usize,
}

impl Nodes {
    pub(super) fn node(&self, at: usize) -> &Node {
        &self.all[at]
    }

    pub(super) fn all(&self) -> &[Node] {
        &self.all
    }

    pub(super) fn current(&self, key: Key) -> Option<usize> {
        self.current.get(&key).copied()
    }

    pub(super) fn currents(&self) -> impl Iterator<Item = usize> + '_ {
        self.current.values().copied()
    }

    pub(super) fn mark(&mut self, at: usize, start: usize) {
        let reads = &mut self.all[at].reads;
        match reads {
            [None, _] => reads[0] = Some(start),
            [Some(first), second @ None] if *first != start => *second = Some(start),
            [Some(_), _] => {}
        }
    }

    pub(super) fn add(&mut self, key: Key, kind: Kind, binding: Option<BindingId>) -> usize {
        let at = self.all.len();
        self.all.push(Node {
            kind,
            key,
            binding,
            previous: self.current.insert(key, at),
            outer: None,
            reads: [None; 2],
            is_declared: matches!(kind, Kind::Declared { .. }),
            made: self.time,
            lineage: self.lineages.len(),
            position: 0,
        });
        self.lineages.push(vec![at]);
        at
    }

    pub(super) fn inherit(&mut self, at: usize) {
        let Some(previous) = self.all[at].previous else {
            return;
        };
        let above = &self.all[previous];
        if matches!(
            above.kind,
            Kind::Builtin | Kind::Deletion { .. } | Kind::HandlerEnd { .. }
        ) {
            return;
        }
        let (reads, is_declared, lineage) = (above.reads, above.is_declared, above.lineage);
        let position = self.lineages[lineage].len();
        self.lineages[lineage].push(at);
        let node = &mut self.all[at];
        node.reads = reads;
        node.is_declared = is_declared;
        node.lineage = lineage;
        node.position = position;
    }

    pub(super) fn shade(&mut self, at: usize, outer: Option<usize>) {
        self.all[at].outer = outer;
    }

    pub(super) fn holds(&self, holder: usize, read: usize, time: usize) -> bool {
        if holder == read {
            return true;
        }
        let (holder, read) = (&self.all[holder], &self.all[read]);
        holder.lineage == read.lineage
            && read.position < holder.position
            && self.lineages[read.lineage]
                .get(read.position + 1)
                .is_some_and(|next| time < self.all[*next].made)
    }
}
