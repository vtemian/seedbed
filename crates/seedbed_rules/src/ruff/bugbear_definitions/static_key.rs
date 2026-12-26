use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{Expr, ExprContext, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const STATIC_KEY_DICT_COMPREHENSION: Rule = Rule {
    name: "static-key-dict-comprehension",
    summary: "a dict comprehension whose key does not depend on the loop",
    advice: "make the key depend on the loop variables",
    origin: Origin::Ruff("B035"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::DictComp) {
        check_comprehension(file, site, found);
    }
}

fn check_comprehension(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::DictComp {
        key, generators, ..
    }) = ast.kind(site.node)
    else {
        return;
    };
    let names = stored_names(ast, ast.list(*generators));
    if is_constant(ast, *key, &names) {
        let text = ast.text(ast.range(*key));
        let message = format!("dictionary comprehension uses static key: `{text}`");
        found.push_range(&file.place, site.range(*key), message);
    }
}

fn stored_names<'ast>(ast: &'ast Ast, generators: &[NodeId]) -> HashSet<Cow<'ast, str>> {
    let mut waiting = generators.to_vec();
    let mut names = HashSet::new();
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Store,
        }) = ast.kind(node)
        {
            names.insert(ast.identifier(*id));
        }
        waiting.extend(ast.children(node));
    }
    names
}

fn is_constant(ast: &Ast, key: NodeId, names: &HashSet<Cow<'_, str>>) -> bool {
    let mut waiting = vec![key];
    while let Some(node) = waiting.pop() {
        let NodeKind::Expr(expression) = ast.kind(node) else {
            return false;
        };
        match expression {
            Expr::Tuple { elts, .. } => waiting.extend_from_slice(ast.list(*elts)),
            Expr::Name { id, .. } => {
                if names.contains(&ast.identifier(*id)) {
                    return false;
                }
            }
            Expr::Attribute { value, .. } => waiting.push(*value),
            Expr::Subscript { value, slice, .. } => waiting.extend([*value, *slice]),
            Expr::BinOp { left, right, .. } => waiting.extend([*left, *right]),
            Expr::BoolOp { values, .. } => waiting.extend_from_slice(ast.list(*values)),
            Expr::UnaryOp { operand, .. } => waiting.push(*operand),
            Expr::Constant { .. } => {}
            Expr::NamedExpr { .. }
            | Expr::Lambda { .. }
            | Expr::IfExp { .. }
            | Expr::Dict { .. }
            | Expr::Set { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::GeneratorExp { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::Call { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::JoinedStr { .. }
            | Expr::TemplateStr { .. }
            | Expr::Starred { .. }
            | Expr::List { .. }
            | Expr::Slice { .. } => return false,
        }
    }
    true
}
