use seedbed_python::{NodeId, NodeKind, Stmt, Tree};

use crate::children::{Child, Children, Field};
use crate::kinds::Kinds;
use crate::node_type::NodeType;

#[derive(Clone, Copy)]
struct Link {
    parent: NodeId,
    field: Field,
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    id: NodeId,
    link: Option<Link>,
    end: usize,
    pub(crate) statement: Option<NodeId>,
    pub(crate) function: Option<NodeId>,
    pub(crate) class: Option<NodeId>,
}

impl Entry {
    fn root(id: NodeId) -> Self {
        Self {
            id,
            link: None,
            end: 0,
            statement: None,
            function: None,
            class: None,
        }
    }

    fn child(&self, kind: &NodeKind, child: Child) -> Self {
        Self {
            id: child.id,
            link: Some(Link {
                parent: self.id,
                field: child.field,
            }),
            end: 0,
            statement: self.statement,
            function: if is_function(kind) {
                Some(self.id)
            } else {
                self.function
            },
            class: if is_class(kind) {
                Some(self.id)
            } else {
                self.class
            },
        }
    }

    pub(crate) fn parent(&self) -> Option<NodeId> {
        self.link.map(|link| link.parent)
    }

    pub(crate) fn field(&self) -> Option<Field> {
        self.link.map(|link| link.field)
    }
}

pub(crate) struct Index {
    entries: Vec<Entry>,
    positions: Vec<Option<usize>>,
    kinds: Kinds,
}

impl Index {
    pub(crate) fn new(tree: &Tree) -> Self {
        let mut index = Self {
            entries: Vec::new(),
            positions: vec![None; tree.nodes.len()],
            kinds: Kinds::new(&[]),
        };
        index.kinds = Kinds::new(&index.walk(tree));
        index.close();
        index
    }

    fn walk(&mut self, tree: &Tree) -> Vec<NodeType> {
        let mut types = Vec::new();
        let mut children = Children::new(tree);
        let mut waiting = vec![Entry::root(tree.root)];
        while let Some(mut entry) = waiting.pop() {
            let at = position(entry.id.0);
            let kind = &tree.nodes[at].kind;
            if matches!(kind, NodeKind::Stmt(_)) {
                entry.statement = Some(entry.id);
            }
            self.positions[at] = Some(self.entries.len());
            self.entries.push(entry);
            types.push(NodeType::of(kind));
            let found = children.of(kind);
            waiting.extend(found.iter().rev().map(|child| entry.child(kind, *child)));
        }
        types
    }

    fn close(&mut self) {
        for at in (0..self.entries.len()).rev() {
            let entry = &mut self.entries[at];
            entry.end = entry.end.max(at + 1);
            let end = entry.end;
            let parent = entry.parent().and_then(|id| self.positions[position(id.0)]);
            if let Some(parent) = parent {
                self.entries[parent].end = self.entries[parent].end.max(end);
            }
        }
    }

    pub(crate) fn nodes(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.entries.iter().map(|entry| entry.id)
    }

    pub(crate) fn of_kind(&self, kind: NodeType) -> impl Iterator<Item = NodeId> + '_ {
        let places = self.kinds.of(kind).iter();
        places.map(|place| self.entries[*place].id)
    }

    pub(crate) fn of_kinds(&self, kinds: &[NodeType]) -> impl Iterator<Item = NodeId> + use<'_> {
        let places = self.kinds.of_any(kinds);
        places.map(|place| self.entries[place].id)
    }

    pub(crate) fn position_of(&self, id: NodeId) -> Option<usize> {
        self.positions.get(position(id.0)).copied().flatten()
    }

    pub(crate) fn entry(&self, id: NodeId) -> Option<&Entry> {
        self.entries.get(self.position_of(id)?)
    }

    pub(crate) fn children(&self, parent: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        let (mut next, end) = self
            .position_of(parent)
            .map_or((0, 0), |at| (at + 1, self.entries[at].end));
        std::iter::from_fn(move || {
            if next >= end {
                return None;
            }
            let entry = &self.entries[next];
            next = entry.end;
            Some(entry.id)
        })
    }
}

pub(crate) fn position(index: u32) -> usize {
    usize::try_from(index).unwrap_or(usize::MAX)
}

pub(crate) fn is_function(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
    )
}

pub(crate) fn is_class(kind: &NodeKind) -> bool {
    matches!(kind, NodeKind::Stmt(Stmt::ClassDef { .. }))
}
