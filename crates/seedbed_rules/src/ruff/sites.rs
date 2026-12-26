use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, QuotedId};

use crate::ruff::trees::{self, Tree};
use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) struct Site<'file> {
    pub(super) ast: &'file Ast,
    pub(super) node: NodeId,
    pub(super) quoted: Option<QuotedId>,
    tree: Tree<'file>,
}

impl Site<'_> {
    pub(super) fn place(self, node: NodeId) -> Place {
        self.tree.place(node)
    }

    pub(super) fn range(self, node: NodeId) -> TextRange {
        self.tree.range(node)
    }
}

pub(super) fn of_kind<'file>(
    file: &FileContext<'file>,
    kind: NodeType,
) -> impl Iterator<Item = Site<'file>> {
    trees::with_quoted(file).flat_map(move |tree| {
        tree.ast.of_kind(kind).map(move |node| Site {
            ast: tree.ast,
            node,
            quoted: tree.quoted,
            tree,
        })
    })
}

pub(super) fn written<'file>(file: &FileContext<'file>, node: NodeId) -> Site<'file> {
    Site {
        ast: file.ast,
        node,
        quoted: None,
        tree: trees::written(file),
    }
}
