use std::collections::{HashMap, HashSet};

use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::{BindingKind, Place, QuotedId, Resolution, SymbolId, is_builtin};

use crate::diagnostic::Diagnostics;
use crate::run::FileContext;

pub(crate) struct Names<'run> {
    file: &'run FileContext<'run>,
    quoted: HashMap<(Option<QuotedId>, u32), QuotedId>,
    written: HashMap<QuotedId, Place>,
    naming: HashSet<SymbolId>,
}

impl<'run> Names<'run> {
    pub(crate) fn new(file: &'run FileContext<'run>) -> Self {
        let semantic = file.semantic;
        let quoted = semantic
            .quoted()
            .map(|(id, quoted)| ((quoted.place.quoted, quoted.place.node.0), id))
            .collect();
        let written = semantic
            .quoted()
            .map(|(id, quoted)| (id, quoted.place))
            .collect();
        let naming = semantic
            .symbols()
            .filter(|(_, symbol)| {
                is_builtin(semantic.name(symbol.name))
                    || symbol.bindings.iter().any(|binding| {
                        matches!(semantic.binding(*binding).kind, BindingKind::Import(_))
                    })
            })
            .map(|(id, _)| id)
            .collect();
        Self {
            file,
            quoted,
            written,
            naming,
        }
    }

    pub(crate) fn tree(&self, place: Place) -> &'run Ast {
        self.file.semantic.tree(self.file.ast, place)
    }

    pub(crate) fn unquoted(&self, place: Place) -> Place {
        let mut place = place;
        while let Some(id) = self.quoted.get(&(place.quoted, place.node.0)) {
            let inner = Place {
                quoted: Some(*id),
                node: place.node,
            };
            place = Place {
                node: self.tree(inner).root(),
                ..inner
            };
        }
        place
    }

    pub(crate) fn may_name(&self, place: Place, paths: &[&str]) -> bool {
        let tree = self.tree(place);
        let mut base = place.node;
        while let NodeKind::Expr(Expr::Attribute { value, .. }) = tree.kind(base) {
            base = *value;
        }
        if !matches!(tree.kind(base), NodeKind::Expr(Expr::Name { .. })) {
            return false;
        }
        let symbol = self.symbol(Place {
            node: base,
            ..place
        });
        symbol.is_none_or(|symbol| self.naming.contains(&symbol))
            && self.file.semantic.may_name(self.file.ast, place, paths)
    }

    pub(crate) fn symbol(&self, place: Place) -> Option<SymbolId> {
        let semantic = self.file.semantic;
        let reference = semantic.reference_at(place)?;
        if let Resolution::Symbol(symbol) = semantic.reference(reference).resolution {
            return Some(symbol);
        }
        None
    }

    pub(crate) fn members(&self, place: Place) -> Vec<Place> {
        let mut found = Vec::new();
        let mut waiting = vec![place];
        while let Some(next) = waiting.pop() {
            let next = self.unquoted(next);
            let tree = self.tree(next);
            let at = |node: NodeId| Place { node, ..next };
            match tree.kind(next.node) {
                NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) => {
                    waiting.extend(tree.list(*elts).iter().rev().map(|node| at(*node)));
                }
                NodeKind::Expr(Expr::BinOp {
                    left,
                    op: Operator::BitOr,
                    right,
                }) => waiting.extend([at(*right), at(*left)]),
                NodeKind::Expr(_)
                | NodeKind::Mod(_)
                | NodeKind::Stmt(_)
                | NodeKind::Comprehension(_)
                | NodeKind::ExceptHandler(_)
                | NodeKind::Arguments(_)
                | NodeKind::Arg(_)
                | NodeKind::Keyword(_)
                | NodeKind::Alias(_)
                | NodeKind::WithItem(_)
                | NodeKind::MatchCase(_)
                | NodeKind::Pattern(_)
                | NodeKind::TypeIgnore(_)
                | NodeKind::TypeParam(_) => found.push(next),
            }
        }
        found
    }

    pub(crate) fn report(&self, place: Place, message: String, found: &mut Diagnostics) {
        let file = self.file;
        let range = file.semantic.range(file.ast, place);
        let mut outer = place;
        while let Some(quoted) = outer.quoted.and_then(|id| self.written.get(&id)) {
            outer = *quoted;
        }
        match file.ast.enclosing_dotted_name(outer.node) {
            Some(subject) => found.push_range_named(&file.place, range, &subject, message),
            None => found.push_range(&file.place, range, message),
        }
    }
}
