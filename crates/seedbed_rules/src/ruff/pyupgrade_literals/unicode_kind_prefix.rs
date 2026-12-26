use seedbed_python::{NodeId, NodeKind, TextRange, TokenKind};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{sites, string_parts, target_version};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNICODE_KIND_PREFIX: Rule = Rule {
    name: "unicode-kind-prefix",
    summary: "a u prefix on a string",
    advice: "remove the prefix",
    origin: Origin::Ruff("UP025"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut unread = None;
    for token in file.ast.tokens() {
        if token.kind != TokenKind::String || !is_marked(file.ast, token.range) {
            continue;
        }
        let unread = unread.get_or_insert_with(|| deferred_annotations(file));
        let before = unread.partition_point(|range| range.start <= token.range.start);
        let is_unread = before
            .checked_sub(1)
            .and_then(|at| unread.get(at))
            .is_some_and(|range| token.range.end <= range.end);
        if !is_unread {
            report(file, token.range, found);
        }
    }
    for site in sites::of_kind(file, NodeType::Constant) {
        if site.quoted.is_some()
            && string_parts::of(site.ast, site.node).any(|part| is_marked(site.ast, part))
        {
            report(file, site.range(site.node), found);
        }
    }
}

fn deferred_annotations(file: &FileContext<'_>) -> Vec<TextRange> {
    if !target_version::defers_annotations(file) {
        return Vec::new();
    }
    let is_stub = target_version::is_stub(file);
    let mut ranges: Vec<TextRange> = file
        .ast
        .of_kind(NodeType::Constant)
        .filter(|node| {
            matches!(
                file.ast.field(*node),
                Some(Field::Annotation | Field::Returns)
            ) || is_stub && starts_type(file, *node)
        })
        .map(|node| file.ast.range(node))
        .collect();
    ranges.sort_unstable_by_key(|range| range.start);
    ranges
}

fn starts_type(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let is_type = |node| file.semantic.in_type_definition(Place::file(node));
    let is_keyword = |node: &NodeId| matches!(ast.kind(*node), NodeKind::Keyword(_));
    let parent = ast.parent(node);
    let outer = match parent.filter(is_keyword) {
        Some(keyword) => ast.parent(keyword),
        None => parent,
    };
    is_type(node) && !outer.is_some_and(is_type)
}

fn is_marked(ast: &Ast, range: TextRange) -> bool {
    ast.text(range).starts_with(['u', 'U'])
}

fn report(file: &FileContext<'_>, range: TextRange, found: &mut Diagnostics) {
    let message = "the u prefix on a string does nothing".to_owned();
    found.push_range(&file.place, range, message);
}
