use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::generated_width::{self, ASSIGN, COMMA};
use crate::ruff::if_chain;
use crate::ruff::simplify_expressions::shared;
use crate::ruff::trees::Tree;
use crate::ruff::typed_bindings::{self, Wanted};
use crate::ruff::{comparable, guard_tests, line_width, side_effects};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_ELSE_BLOCK_INSTEAD_OF_DICT_GET: Rule = Rule {
    name: "if-else-block-instead-of-dict-get",
    summary: "a membership test that picks a value or a default",
    advice: "use dict.get",
    origin: Origin::Ruff("SIM401"),
    exempt_roles: &[],
    check: Check::File(check),
};

const MESSAGE: &str = "use `dict.get` with a default instead of testing for the key";

#[derive(Clone, Copy)]
struct Lookup {
    key: NodeId,
    dict: NodeId,
    found: NodeId,
    missing: NodeId,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if is_block(file, node) {
            found.push(file, node, MESSAGE.to_owned());
        }
    }
    for (tree, node) in shared::of_kind(file, NodeType::IfExp) {
        if is_expression(file, tree, node) {
            found.push_range(&file.place, tree.range(node), MESSAGE.to_owned());
        }
    }
}

fn lookup(ast: &Ast, test: NodeId, (body, orelse): (NodeId, NodeId)) -> Option<Lookup> {
    let (key, op, dict) = shared::comparison(ast, test)?;
    let (found, missing) = match op {
        CmpOperator::In => (body, orelse),
        CmpOperator::NotIn => (orelse, body),
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::Lt
        | CmpOperator::LtE
        | CmpOperator::Gt
        | CmpOperator::GtE
        | CmpOperator::Is
        | CmpOperator::IsNot => return None,
    };
    Some(Lookup {
        key,
        dict,
        found,
        missing,
    })
}

fn is_subscript(ast: &Ast, value: NodeId, lookup: Lookup) -> bool {
    let NodeKind::Expr(Expr::Subscript {
        value: subscripted,
        slice,
        ..
    }) = ast.kind(value)
    else {
        return false;
    };
    comparable::same(ast, *slice, lookup.key) && comparable::same(ast, lookup.dict, *subscripted)
}

fn is_expression(file: &FileContext<'_>, tree: Tree<'_>, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::IfExp { test, body, orelse }) = tree.ast.kind(node) else {
        return false;
    };
    let Some(lookup) = lookup(tree.ast, *test, (*body, *orelse)) else {
        return false;
    };
    is_subscript(tree.ast, lookup.found, lookup)
        && !side_effects::contains_effect_at(file, tree.place(lookup.missing))
}

fn assignment(ast: &Ast, statements: &[NodeId]) -> Option<(NodeId, NodeId)> {
    let [only] = statements else {
        return None;
    };
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(*only) else {
        return None;
    };
    let [target] = ast.list(*targets) else {
        return None;
    };
    Some((*target, *value))
}

fn is_block(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    if if_chain::is_elif(ast, node) {
        return false;
    }
    let Some(chain) = if_chain::read(ast, node) else {
        return false;
    };
    let [branch] = chain.branches.as_slice() else {
        return false;
    };
    let (Some((target, value)), Some((other, otherwise))) = (
        assignment(ast, branch.body),
        assignment(ast, chain.otherwise),
    ) else {
        return false;
    };
    let Some(lookup) = lookup(ast, branch.test, (value, otherwise)) else {
        return false;
    };
    shared::name(ast, lookup.dict).is_some()
        && is_subscript(ast, lookup.found, lookup)
        && comparable::same(ast, target, other)
        && typed_bindings::only_names(file, Place::file(lookup.dict), Wanted::Dict)
        && !guard_tests::is_version_or_type_checking_test(file, branch.test)
        && !side_effects::contains_effect(file, lookup.missing)
        && fits(file, node, (target, lookup))
}

fn fits(file: &FileContext<'_>, node: NodeId, (target, lookup): (NodeId, Lookup)) -> bool {
    let ast = file.ast;
    let width = generated_width::of(ast, target, ASSIGN)
        + " = ".len()
        + generated_width::of(ast, lookup.dict, u8::MAX)
        + ".get(".len()
        + generated_width::of(ast, lookup.key, COMMA)
        + ", ".len()
        + generated_width::of(ast, lookup.missing, COMMA)
        + ")".len();
    line_width::fits_after_indent(ast, ast.range(node).start, width)
}
