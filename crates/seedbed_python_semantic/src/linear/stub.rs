use std::collections::HashMap;

use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use super::header::contains;
use crate::Semantic;
use crate::scope::Place;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Delay {
    Base,
    Type,
}

#[derive(Default)]
pub(super) struct Delays {
    known: HashMap<u32, Option<Delay>>,
}

impl Delays {
    pub(super) fn of(&mut self, model: &Semantic, ast: &Ast, node: NodeId) -> Option<Delay> {
        let mut passed = Vec::new();
        let mut child = node;
        let delay = loop {
            if let Some(known) = self.known.get(&child.0) {
                break *known;
            }
            passed.push(child.0);
            if model.in_type_definition(Place::file(child)) {
                break Some(Delay::Type);
            }
            let Some(parent) = ast.parent(child) else {
                break None;
            };
            if let NodeKind::Stmt(Stmt::ClassDef {
                bases, keywords, ..
            }) = ast.kind(parent)
            {
                let is_base = contains(ast, *bases, child) || contains(ast, *keywords, child);
                break is_base.then_some(Delay::Base);
            }
            if matches!(ast.kind(parent), NodeKind::Stmt(_)) {
                break None;
            }
            child = parent;
        };
        self.known
            .extend(passed.into_iter().map(|node| (node, delay)));
        delay
    }
}
