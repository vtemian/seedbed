use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::hashable_keys::{self, Shape};
use crate::diagnostic::Diagnostics;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTI_VALUE_REPEATED_KEY_LITERAL: Rule = Rule {
    name: "multi-value-repeated-key-literal",
    summary: "a dictionary literal repeats a literal key",
    advice: "keep one entry for each key",
    origin: Origin::Ruff("F601"),
    exempt_roles: &[],
    check: Check::File(check_multi_value_repeated_key_literal),
};

pub(super) const MULTI_VALUE_REPEATED_KEY_VARIABLE: Rule = Rule {
    name: "multi-value-repeated-key-variable",
    summary: "a dictionary literal repeats a variable key",
    advice: "keep one entry for each key",
    origin: Origin::Ruff("F602"),
    exempt_roles: &[],
    check: Check::File(check_multi_value_repeated_key_variable),
};

fn check_multi_value_repeated_key_literal(file: &FileContext<'_>, found: &mut Diagnostics) {
    repeated(file, Shape::Literal, found);
}

fn check_multi_value_repeated_key_variable(file: &FileContext<'_>, found: &mut Diagnostics) {
    repeated(file, Shape::Variable, found);
}

fn repeated(file: &FileContext<'_>, shape: Shape, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::Dict) {
            for key in repeats(tree.ast, node, shape) {
                let written = tree.ast.text(tree.ast.range(key));
                let message = format!("dictionary key `{written}` repeated");
                found.push_range(&file.place, tree.range(key), message);
            }
        }
    }
}

fn repeats(ast: &Ast, dict: NodeId, shape: Shape) -> Vec<NodeId> {
    let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(dict) else {
        return Vec::new();
    };
    let keys: Vec<NodeId> = ast.optional_list(*keys).iter().flatten().copied().collect();
    if !keys
        .iter()
        .skip(1)
        .any(|key| hashable_keys::shape(ast, *key) == Some(shape))
    {
        return Vec::new();
    }
    let mut seen = HashSet::with_capacity(keys.len());
    keys.into_iter()
        .filter(|key| {
            !seen.insert(hashable_keys::read(ast, *key))
                && hashable_keys::shape(ast, *key) == Some(shape)
        })
        .collect()
}
