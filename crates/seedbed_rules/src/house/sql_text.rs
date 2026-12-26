use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Constant, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::house::reporting::{report, repr};
use crate::house::sql_shape::{HOLE, is_sql};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const SHOWN: usize = 40;

pub(crate) const SQL_TEXT: Rule = Rule {
    name: "sql-text",
    summary: "SQL text outside the modules that own it",
    advice: "use the models, or add the module to owners.sql",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let owners = &file.config.owners.sql;
    if owners.iter().any(|owner| owner.covers(file.place.path)) {
        return;
    }
    let mut texts: Vec<(usize, NodeId, String)> = file
        .ast
        .of_kinds(&[
            NodeType::JoinedStr,
            NodeType::TemplateStr,
            NodeType::Constant,
        ])
        .filter_map(|node| {
            let text = text_of(file, node)?;
            is_sql(&text).then(|| (file.ast.range(node).start, node, text))
        })
        .collect();
    texts.sort_by_key(|(start, _, _)| *start);
    let mut lines = HashSet::new();
    for (start, node, text) in texts {
        if lines.insert(file.place.lines.position(start).line) {
            let shown: String = text.trim_matches(is_space).chars().take(SHOWN).collect();
            report(found, file, node, format!("SQL text {}", repr(&shown)));
        }
    }
}

pub(super) fn is_space(character: char) -> bool {
    character.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&character)
}

fn text_of(file: &FileContext<'_>, node: NodeId) -> Option<String> {
    if is_interpolated(file, node) {
        let pieces = file.ast.children(node);
        return Some(pieces.map(|piece| piece_text(file, piece)).collect());
    }
    let inside = file
        .ast
        .parent(node)
        .is_some_and(|parent| is_interpolated(file, parent));
    if inside && file.ast.field(node) == Some(Field::Values) {
        return None;
    }
    constant_text(file, node)
}

fn is_interpolated(file: &FileContext<'_>, node: NodeId) -> bool {
    matches!(
        file.ast.kind(node),
        NodeKind::Expr(Expr::JoinedStr { .. } | Expr::TemplateStr { .. })
    )
}

fn piece_text(file: &FileContext<'_>, piece: NodeId) -> String {
    constant_text(file, piece).unwrap_or_else(|| HOLE.to_string())
}

fn constant_text(file: &FileContext<'_>, node: NodeId) -> Option<String> {
    match file.ast.constant(node)? {
        Constant::Text(text) => Some(text.into_owned()),
        Constant::Bytes(bytes) => Some(String::from_utf8_lossy(&bytes).into_owned()),
        Constant::Integer(_)
        | Constant::Float(_)
        | Constant::Imaginary(_)
        | Constant::Bool(_)
        | Constant::None
        | Constant::Ellipsis => None,
    }
}
