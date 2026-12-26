use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain::{self, Chain};
use crate::ruff::{guard_tests, side_effects};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_ELSE_BLOCK_INSTEAD_OF_DICT_LOOKUP: Rule = Rule {
    name: "if-else-block-instead-of-dict-lookup",
    summary: "a chain of equality tests that only returns a value",
    advice: "look the value up in a dictionary",
    origin: Origin::Ruff("SIM116"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        if is_lookup(file, node) {
            let message = "look the value up in a dictionary";
            found.push(file, node, message.to_owned());
        }
    }
}

fn is_lookup(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    if if_chain::is_elif(ast, node) {
        return false;
    }
    let Some(chain) = if_chain::read(ast, node) else {
        return false;
    };
    if keys(ast, &chain).is_none_or(|keys| keys < 3) {
        return false;
    }
    let test = chain.branches.first().map(|branch| branch.test);
    test.is_some_and(|test| !guard_tests::is_version_or_type_checking_test(file, test))
        && returns(file, &chain)
}

fn keys(ast: &Ast, chain: &Chain<'_>) -> Option<usize> {
    let mut target = None;
    let mut keys = HashSet::new();
    for branch in &chain.branches {
        let (name, key) = equality(ast, branch.test)?;
        if *target.get_or_insert_with(|| name.clone()) != name {
            return None;
        }
        keys.insert(key);
    }
    Some(keys.len())
}

fn equality(ast: &Ast, test: NodeId) -> Option<(Cow<'_, str>, String)> {
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(test)
    else {
        return None;
    };
    let ([CmpOperator::Eq], [right]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*left) else {
        return None;
    };
    if !matches!(ast.kind(*right), NodeKind::Expr(Expr::Constant { .. })) {
        return None;
    }
    Some((ast.identifier(*id), format!("{:?}", ast.constant(*right)?)))
}

fn returns(file: &FileContext<'_>, chain: &Chain<'_>) -> bool {
    let bodies = chain.branches.iter().map(|branch| branch.body);
    let otherwise = (!chain.otherwise.is_empty()).then_some(chain.otherwise);
    bodies.chain(otherwise).all(|body| {
        let [only] = body else {
            return false;
        };
        matches!(
            file.ast.kind(*only),
            NodeKind::Stmt(Stmt::Return { value })
                if value.is_none_or(|value| !side_effects::contains_effect(file, value))
        )
    })
}
