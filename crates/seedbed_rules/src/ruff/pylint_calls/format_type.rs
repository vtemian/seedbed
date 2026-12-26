use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::percent_format::{self, Part};
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, string_parts};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BAD_STRING_FORMAT_TYPE: Rule = Rule {
    name: "bad-string-format-type",
    summary: "a percent format type that does not match the value",
    advice: "use a format type that the value supports",
    origin: Origin::Ruff("PLE1307"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
struct Wanted<'text> {
    key: Option<&'text str>,
    conversion: char,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BinOp) {
        let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::Mod,
            right,
        }) = site.ast.kind(site.node)
        else {
            continue;
        };
        if constant_values::text(site.ast, *left).is_some() && !is_valid(site, (*left, *right)) {
            let message = "format type does not match argument type";
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn is_valid(site: Site<'_>, (left, right): (NodeId, NodeId)) -> bool {
    let wanted: Vec<Wanted<'_>> = string_parts::of(site.ast, left)
        .filter_map(|range| Some(string_parts::split(site.ast.text(range))?.content))
        .filter_map(|content| percent_format::parse(content).ok())
        .flatten()
        .filter_map(|part| match part {
            Part::Spec(spec) => Some(Wanted {
                key: spec.key,
                conversion: spec.conversion,
            }),
            Part::Literal(_) => None,
        })
        .collect();
    accepts(site.ast, &wanted, right)
}

fn accepts(ast: &Ast, wanted: &[Wanted<'_>], right: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(right) {
        let elements = ast.list(*elts);
        return wanted.len() > elements.len()
            || wanted
                .iter()
                .zip(elements)
                .all(|(wanted, element)| fits(ast, wanted.conversion, *element));
    }
    if let NodeKind::Expr(Expr::Dict { keys, values }) = ast.kind(right) {
        let keys = ast.optional_list(*keys);
        return wanted.len() > keys.len() || accepts_items(ast, wanted, keys, ast.list(*values));
    }
    match wanted {
        [only] => fits(ast, only.conversion, right),
        _ => true,
    }
}

fn accepts_items(
    ast: &Ast,
    wanted: &[Wanted<'_>],
    keys: &[Option<NodeId>],
    values: &[NodeId],
) -> bool {
    let by_key: HashMap<&str, char> = wanted
        .iter()
        .filter_map(|wanted| Some((wanted.key?, wanted.conversion)))
        .collect();
    for (key, value) in keys.iter().zip(values) {
        let Some(name) = key.and_then(|key| constant_values::text(ast, key)) else {
            return true;
        };
        let Some(conversion) = by_key.get(&*name) else {
            return true;
        };
        if !fits(ast, *conversion, *value) {
            return false;
        }
    }
    true
}

fn fits(ast: &Ast, conversion: char, value: NodeId) -> bool {
    match python_type::of(ast, value) {
        Resolved::Atom(found) => {
            let is_one_character = conversion == 'c'
                && constant_values::text(ast, value).is_some_and(|text| text.chars().count() == 1);
            is_one_character || is_compatible(conversion, found)
        }
        Resolved::Union => atoms(ast, value)
            .into_iter()
            .all(|found| is_compatible(conversion, found)),
        Resolved::Unknown | Resolved::TypeError => true,
    }
}

fn atoms(ast: &Ast, value: NodeId) -> Vec<PythonType> {
    let mut found = Vec::new();
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::IfExp { body, orelse, .. }) = ast.kind(node) {
            waiting.extend([*body, *orelse]);
        } else if let NodeKind::Expr(Expr::BoolOp { values, .. }) = ast.kind(node) {
            waiting.extend(ast.list(*values));
        } else if let NodeKind::Expr(Expr::NamedExpr { value, .. }) = ast.kind(node) {
            waiting.push(*value);
        } else if let Resolved::Atom(atom) = python_type::of(ast, node) {
            found.push(atom);
        }
    }
    found
}

fn is_compatible(conversion: char, found: PythonType) -> bool {
    let is_any = matches!(conversion, 'r' | 's' | 'a' | 'i' | 'u');
    match found {
        PythonType::String
        | PythonType::Bytes
        | PythonType::List
        | PythonType::Dict
        | PythonType::Set
        | PythonType::Tuple
        | PythonType::Generator
        | PythonType::Ellipsis
        | PythonType::None
        | PythonType::Complex => is_any,
        PythonType::Integer | PythonType::Bool => true,
        PythonType::Float => !matches!(conversion, 'b' | 'c' | 'o' | 'x' | 'X'),
    }
}
