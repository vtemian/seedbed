use std::collections::HashSet;

use seedbed_project::{Owned, OwnedKind};
use seedbed_python::{Expr, NodeId, NodeKind, TextRange, TokenKind};
use seedbed_python_ast::{Ast, Constant, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const OWNED_LITERALS: Rule = Rule {
    name: "owned-literals",
    summary: "a literal or a name written outside the files that own it",
    advice: "use what the owning module offers, or add the file to the row's owners",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for row in &file.config.owned {
        if !applies(row, file.place.path) {
            continue;
        }
        match row.kind {
            OwnedKind::DictKey => dict_keys(file, &row.value, found),
            OwnedKind::StringPrefix => string_prefixes(file, &row.value, found),
            OwnedKind::Identifier => identifiers(file, &row.value, found),
        }
    }
}

fn applies(row: &Owned, path: &str) -> bool {
    let is_within = row.within.is_empty() || row.within.iter().any(|entry| entry.covers(path));
    is_within && !row.owners.iter().any(|entry| entry.covers(path))
}

fn dict_keys(file: &FileContext<'_>, value: &str, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Dict) {
        let is_key = file.ast.children(node).any(|child| {
            file.ast.field(child) == Some(Field::Keys)
                && matches!(file.ast.constant(child), Some(Constant::Text(key)) if key == value)
        });
        if is_key {
            let message = format!("a dict sets the key `{value}` outside its owners");
            found.push(file, node, message);
        }
    }
}

fn string_prefixes(file: &FileContext<'_>, value: &str, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::Constant) {
        let starts = matches!(
            file.ast.constant(node),
            Some(Constant::Text(text)) if text.starts_with(value)
        );
        if starts && !continues_a_string(file.ast, node) {
            let message = format!("a string starts with `{value}` outside its owners");
            found.push(file, node, message);
        }
    }
}

fn continues_a_string(ast: &Ast, node: NodeId) -> bool {
    let Some(parent) = ast.parent(node) else {
        return false;
    };
    matches!(
        ast.kind(parent),
        NodeKind::Expr(Expr::JoinedStr { values } | Expr::TemplateStr { values })
            if ast.list(*values).first().is_some_and(|first| first.0 != node.0)
    )
}

fn identifiers(file: &FileContext<'_>, value: &str, found: &mut Diagnostics) {
    let tokens = file.ast.tokens().iter();
    let mut ranges: Vec<TextRange> = tokens
        .filter(|token| token.kind == TokenKind::Name && file.ast.text(token.range) == value)
        .map(|token| token.range)
        .collect();
    ranges.extend(quoted(file, value));
    ranges.sort_unstable_by_key(|range| range.start);
    let mut lines = HashSet::new();
    for range in ranges {
        if lines.insert(file.place.lines.position(range.start).line) {
            let message = format!("`{value}` is named outside its owners");
            found.push_range(&file.place, range, message);
        }
    }
}

fn quoted(file: &FileContext<'_>, value: &str) -> Vec<TextRange> {
    let mut ranges = Vec::new();
    for (id, quoted) in file.semantic.quoted() {
        let tree = quoted.annotation.ast();
        let named = tree
            .of_kinds(&[NodeType::Name, NodeType::Attribute])
            .filter(|node| {
                let NodeKind::Expr(
                    Expr::Name { id: range, .. } | Expr::Attribute { attr: range, .. },
                ) = tree.kind(*node)
                else {
                    return false;
                };
                tree.identifier(*range) == value
            });
        ranges.extend(named.map(|node| {
            let place = Place {
                node,
                quoted: Some(id),
            };
            file.semantic.range(file.ast, place)
        }));
    }
    ranges
}
