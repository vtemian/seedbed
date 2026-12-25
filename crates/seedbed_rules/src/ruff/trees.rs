use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{QuotedId, Semantic};

use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) struct Tree<'file> {
    pub(super) ast: &'file Ast,
    semantic: &'file Semantic,
    quoted: Option<QuotedId>,
}

impl Tree<'_> {
    pub(super) fn range(self, node: NodeId) -> TextRange {
        match self.quoted {
            Some(quoted) => self.semantic.reported_range(quoted, node),
            None => self.ast.range(node),
        }
    }
}

pub(super) fn with_quoted<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Tree<'file>> {
    let semantic = file.semantic;
    let written = Tree {
        ast: file.ast,
        semantic,
        quoted: None,
    };
    let quoted = semantic.quoted().map(move |(id, quoted)| Tree {
        ast: quoted.annotation.ast(),
        semantic,
        quoted: Some(id),
    });
    std::iter::once(written).chain(quoted)
}
