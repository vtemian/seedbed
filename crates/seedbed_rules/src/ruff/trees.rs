use std::borrow::Cow;

use seedbed_python::{NodeId, TextRange};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{Place, QualifiedName, QuotedId, Semantic};

use crate::ruff::call_arguments;
use crate::run::FileContext;

#[derive(Clone, Copy)]
pub(super) struct Tree<'file> {
    pub(super) ast: &'file Ast,
    semantic: &'file Semantic,
    pub(super) quoted: Option<QuotedId>,
}

impl<'file> Tree<'file> {
    pub(super) fn place(self, node: NodeId) -> Place {
        Place {
            quoted: self.quoted,
            node,
        }
    }

    pub(super) fn callee(
        self,
        file: &FileContext<'file>,
        node: NodeId,
    ) -> Option<Cow<'file, QualifiedName>> {
        if self.quoted.is_none() {
            return file.semantic.callee(file.ast, node).map(Cow::Borrowed);
        }
        let call = call_arguments::call(self.ast, node)?;
        file.semantic
            .qualified_name(file.ast, self.place(call.func))
            .map(Cow::Owned)
    }

    pub(super) fn statement(self, file: &FileContext<'_>, node: NodeId) -> Option<NodeId> {
        let mut place = self.place(node);
        while let Some(id) = place.quoted {
            let mut quoted = self.semantic.quoted();
            place = quoted.find(|(other, _)| *other == id)?.1.place;
        }
        file.ast.enclosing_statement(place.node)
    }

    pub(super) fn range(self, node: NodeId) -> TextRange {
        match self.quoted {
            Some(quoted) => self.semantic.reported_range(quoted, node),
            None => self.ast.range(node),
        }
    }

    pub(super) fn verbatim_range(self, range: TextRange) -> Option<TextRange> {
        match self.quoted {
            Some(quoted) => self.semantic.verbatim_range(quoted, range),
            None => Some(range),
        }
    }
}

pub(super) fn written<'file>(file: &FileContext<'file>) -> Tree<'file> {
    Tree {
        ast: file.ast,
        semantic: file.semantic,
        quoted: None,
    }
}

pub(super) fn with_quoted<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Tree<'file>> {
    let semantic = file.semantic;
    let quoted = semantic
        .quoted()
        .filter(|(_, quoted)| !quoted.annotation.is_indented())
        .map(move |(id, quoted)| Tree {
            ast: quoted.annotation.ast(),
            semantic,
            quoted: Some(id),
        });
    std::iter::once(written(file)).chain(quoted)
}
