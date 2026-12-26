use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const YIELD_OUTSIDE_FUNCTION: Rule = Rule {
    name: "yield-outside-function",
    summary: "a yield or await outside a function",
    advice: "move it into a function",
    origin: Origin::Ruff("F704"),
    exempt_roles: &[],
    check: Check::File(check_yield_outside_function),
};

pub(super) const RETURN_OUTSIDE_FUNCTION: Rule = Rule {
    name: "return-outside-function",
    summary: "a return outside a function",
    advice: "move the return into a function",
    origin: Origin::Ruff("F706"),
    exempt_roles: &[],
    check: Check::File(check_return_outside_function),
};

#[derive(Clone, Copy)]
pub(in crate::ruff) enum Keyword {
    Yield,
    YieldFrom,
    Await,
}

impl Keyword {
    fn message(self) -> &'static str {
        match self {
            Self::Yield => "`yield` outside of a function",
            Self::YieldFrom => "`yield from` outside of a function",
            Self::Await => "`await` outside of a function",
        }
    }
}

fn check_yield_outside_function(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (kind, keyword) in [
        (NodeType::Yield, Keyword::Yield),
        (NodeType::YieldFrom, Keyword::YieldFrom),
        (NodeType::Await, Keyword::Await),
    ] {
        for node in file.ast.of_kind(kind) {
            if !is_allowed(file, Place::file(node), keyword) {
                found.push(file, node, keyword.message().to_owned());
            }
        }
    }
}

fn check_return_outside_function(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Return) {
        let scope = file.semantic.scope_of(Place::file(node));
        let kind = scope.map(|scope| file.semantic.scope(scope).kind);
        if !matches!(kind, Some(ScopeKind::Function | ScopeKind::Lambda)) {
            let message = "`return` outside of a function";
            found.push(file, node, message.to_owned());
        }
    }
}

pub(in crate::ruff) fn is_allowed(file: &FileContext<'_>, place: Place, keyword: Keyword) -> bool {
    let mut next = file.semantic.scope_of(place);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        match scope.kind {
            ScopeKind::Function | ScopeKind::Lambda => return true,
            ScopeKind::Class => return false,
            ScopeKind::Generator => return matches!(keyword, Keyword::Await),
            ScopeKind::Comprehension if !matches!(keyword, Keyword::Await) => return false,
            ScopeKind::Comprehension
            | ScopeKind::Module
            | ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation => next = scope.parent,
        }
    }
    false
}
