use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Annotation, Ast, Constant, Field, NodeType};
use seedbed_python_semantic::{Place, Resolution, SymbolId};

use crate::diagnostic::Diagnostics;
use crate::house::annotation::{assigned_value, child_in, last_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const UNTYPED: [&str; 5] = ["dict", "Dict", "Mapping", "MutableMapping", "Any"];
const MAPPINGS: [&str; 4] = ["dict", "Dict", "Mapping", "MutableMapping"];
const COLLECTIONS: [&str; 9] = [
    "list",
    "List",
    "tuple",
    "Tuple",
    "Sequence",
    "Iterable",
    "set",
    "Set",
    "frozenset",
];

pub(crate) const RECORD_SHAPES: Rule = Rule {
    name: "record-shapes",
    summary: "a named record typed or read as a dict",
    advice: "give the record a class and use its attributes",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script],
    check: Check::File(check),
};

struct Declared<'ast> {
    kind: &'static str,
    name: Cow<'ast, str>,
    annotation: Option<NodeId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    One,
    Many,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.config.records.is_empty() {
        return;
    }
    let mut constants = HashMap::new();
    for node in file.ast.of_kinds(&[
        NodeType::Arg,
        NodeType::AnnAssign,
        NodeType::Subscript,
        NodeType::Call,
    ]) {
        check_declared(file, node, found);
        if let Some(value) = read_value(file, node, &mut constants) {
            check_read(file, node, value, found);
        }
    }
}

fn check_declared(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    if let NodeKind::Arg(arg) = ast.kind(node) {
        let declared = Declared {
            kind: "parameter",
            name: ast.identifier(arg.arg),
            annotation: child_in(ast, node, Field::Annotation),
        };
        check_annotated(file, node, &declared, found);
    }
    if let NodeKind::Stmt(Stmt::AnnAssign {
        target, annotation, ..
    }) = ast.kind(node)
        && let Some(name) = plain_name(ast, *target)
    {
        let declared = Declared {
            kind: "variable",
            name,
            annotation: Some(*annotation),
        };
        check_annotated(file, node, &declared, found);
    }
}

type StringConstants = HashMap<SymbolId, bool>;

fn read_value(
    file: &FileContext<'_>,
    node: NodeId,
    constants: &mut StringConstants,
) -> Option<NodeId> {
    let ast = file.ast;
    if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(node) {
        return is_string_key(file, *slice, constants).then_some(*value);
    }
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node)
        && let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func)
        && ast.identifier(*attr) == "get"
    {
        return Some(*value);
    }
    None
}

fn is_string_key(file: &FileContext<'_>, key: NodeId, constants: &mut StringConstants) -> bool {
    is_string(file.ast, key) || names_a_string(file, key, constants)
}

fn is_string(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.constant(node), Some(Constant::Text(_)))
        || matches!(ast.kind(node), NodeKind::Expr(Expr::JoinedStr { .. }))
}

fn names_a_string(file: &FileContext<'_>, name: NodeId, constants: &mut StringConstants) -> bool {
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(name)) else {
        return false;
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return false;
    };
    *constants
        .entry(symbol)
        .or_insert_with(|| is_string_constant(file, symbol))
}

fn is_string_constant(file: &FileContext<'_>, symbol: SymbolId) -> bool {
    let semantic = file.semantic;
    let bindings = &semantic.symbol(symbol).bindings;
    !bindings.is_empty()
        && bindings.iter().all(|binding| {
            let bound = semantic.binding(*binding).place;
            bound.quoted.is_none()
                && assigned_value(file.ast, bound.node)
                    .is_some_and(|value| is_string(file.ast, value))
        })
}

fn plain_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}

fn shape(records: &[String], name: &str) -> Option<Shape> {
    if !records.iter().any(|record| record == name) {
        return None;
    }
    let is_plural = name
        .strip_suffix('s')
        .is_some_and(|single| records.iter().any(|record| record == single));
    Some(if is_plural { Shape::Many } else { Shape::One })
}

fn check_annotated(
    file: &FileContext<'_>,
    node: NodeId,
    declared: &Declared<'_>,
    found: &mut Diagnostics,
) {
    let Declared {
        kind,
        name,
        annotation,
    } = declared;
    let Some(wanted) = shape(&file.config.records, name) else {
        return;
    };
    let Some(annotation) = *annotation else {
        return;
    };
    if is_untyped(file, annotation, wanted) {
        let written = file.ast.text(file.ast.range(annotation));
        let message = format!(
            "{kind} {name}: {written} is an untyped record; annotate it with its record class"
        );
        report(file, node, message, found);
    }
}

fn check_read(file: &FileContext<'_>, read: NodeId, value: NodeId, found: &mut Diagnostics) {
    let Some(name) = plain_name(file.ast, value) else {
        return;
    };
    if shape(&file.config.records, &name) == Some(Shape::One) {
        let written = file.ast.text(file.ast.range(read));
        let message = format!("{written} reads the record by key; use its attribute");
        report(file, read, message, found);
    }
}

fn report(file: &FileContext<'_>, node: NodeId, message: String, found: &mut Diagnostics) {
    match file.ast.enclosing_dotted_name(node) {
        Some(owner) => found.push_named(file, node, &owner, message),
        None => found.push(file, node, message),
    }
}

fn is_untyped(file: &FileContext<'_>, annotation: NodeId, wanted: Shape) -> bool {
    let mut quoted = Vec::new();
    let resolved = |node| {
        let name = file.semantic.qualified_name(file.ast, Place::file(node));
        name.and_then(|name| name.path.rsplit('.').next().map(str::to_owned))
    };
    if search(file.ast, (annotation, wanted), &resolved, &mut quoted) {
        return true;
    }
    while let Some((inner, wanted)) = quoted.pop() {
        let ast = inner.ast();
        if search(ast, (ast.root(), wanted), &|_| None, &mut quoted) {
            return true;
        }
    }
    false
}

fn search<F: Fn(NodeId) -> Option<String>>(
    ast: &Ast,
    first: (NodeId, Shape),
    resolved: &F,
    quoted: &mut Vec<(Annotation, Shape)>,
) -> bool {
    let named = |node| resolved(node).or_else(|| last_name(ast, node).map(Cow::into_owned));
    let mut waiting = vec![first];
    while let Some((node, wanted)) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::BitOr,
            right,
        }) = kind
        {
            waiting.extend([(*left, wanted), (*right, wanted)]);
        } else if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
            let Some(base) = named(*value) else {
                continue;
            };
            let members = members(ast, *slice);
            if base == "Optional" || base == "Union" {
                waiting.extend(members.iter().map(|member| (*member, wanted)));
            } else if base == "Annotated" {
                waiting.extend(members.first().map(|member| (*member, wanted)));
            } else if wanted == Shape::Many && COLLECTIONS.contains(&&*base) {
                waiting.extend(members.iter().map(|member| (*member, Shape::One)));
            } else if wanted == Shape::Many && MAPPINGS.contains(&&*base) {
                waiting.extend(members.last().map(|member| (*member, Shape::One)));
            } else if UNTYPED.contains(&&*base) {
                return true;
            }
        } else if matches!(ast.constant(node), Some(Constant::Text(_))) {
            quoted.extend(ast.quoted_annotation(node).map(|inner| (inner, wanted)));
        } else if named(node).is_some_and(|name| UNTYPED.contains(&&*name)) {
            return true;
        }
    }
    false
}

fn members(ast: &Ast, slice: NodeId) -> Vec<NodeId> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(slice) {
        return ast.list(*elts).to_vec();
    }
    vec![slice]
}
