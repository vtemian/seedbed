use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INVALID_INDEX_TYPE: Rule = Rule {
    name: "invalid-index-type",
    summary: "a list, tuple or string indexed with a wrong type",
    advice: "index with an integer or a slice",
    origin: Origin::Ruff("RUF016"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Subscript) {
        check_subscript(file, site, found);
    }
}

fn check_subscript(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(site.node) else {
        return;
    };
    let Some(indexed) = indexed_type(ast, *value) else {
        return;
    };
    if let NodeKind::Expr(Expr::Slice { lower, upper, step }) = ast.kind(*slice) {
        for bound in [lower, upper, step].into_iter().flatten() {
            let wrong =
                checkable(ast, *bound).filter(|kind| !matches!(*kind, "int" | "None" | "bool"));
            if let Some(kind) = wrong {
                let message = format!("slice of a {indexed} uses a {kind} instead of an integer");
                found.push_range(&file.place, site.range(*bound), message);
            }
        }
        return;
    }
    let wrong = checkable(ast, *slice).filter(|kind| !matches!(*kind, "int" | "bool"));
    if let Some(kind) = wrong {
        let message = format!("a {indexed} is indexed with a {kind}, not an integer or a slice");
        found.push_range(&file.place, site.range(*slice), message);
    }
}

fn indexed_type(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let kind = checkable(ast, node)?;
    matches!(
        kind,
        "list" | "list comprehension" | "tuple" | "str" | "bytes"
    )
    .then_some(kind)
}

fn checkable(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return None;
    };
    match expression {
        Expr::Constant { value, .. } => Some(constant_type(value.kind)),
        Expr::TemplateStr { .. } => Some("Template"),
        Expr::JoinedStr { .. } => Some("str"),
        Expr::List { .. } => Some("list"),
        Expr::ListComp { .. } => Some("list comprehension"),
        Expr::SetComp { .. } => Some("set comprehension"),
        Expr::DictComp { .. } => Some("dict comprehension"),
        Expr::Set { .. } => Some("set"),
        Expr::Dict { .. } => Some("dict"),
        Expr::Tuple { .. } => Some("tuple"),
        Expr::Slice { .. } => Some("slice"),
        Expr::GeneratorExp { .. } => Some("generator"),
        Expr::Lambda { .. } => Some("lambda"),
        Expr::BoolOp { .. }
        | Expr::NamedExpr { .. }
        | Expr::BinOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::IfExp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Compare { .. }
        | Expr::Call { .. }
        | Expr::FormattedValue { .. }
        | Expr::Interpolation { .. }
        | Expr::Attribute { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::Name { .. } => None,
    }
}

fn constant_type(kind: LiteralKind) -> &'static str {
    match kind {
        LiteralKind::Int => "int",
        LiteralKind::Float => "float",
        LiteralKind::Complex => "complex",
        LiteralKind::Str => "str",
        LiteralKind::Bytes => "bytes",
        LiteralKind::True | LiteralKind::False => "bool",
        LiteralKind::None => "None",
        LiteralKind::Ellipsis => "ellipsis",
    }
}
