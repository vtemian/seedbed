use seedbed_project::Role;
use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::house::annotation::{
    Model, TypePositions, Typing, child_in, last_name, parameters, text_holds,
};
use crate::house::written::written;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const PARAMETER_SUFFIXES: [&str; 3] = ["Deps", "Dependencies", "Runtime"];
const CLASS_SUFFIXES: [&str; 4] = ["Deps", "Dependencies", "Runtime", "Controls"];

pub(crate) const NO_DEPS_BAGS: Rule = Rule {
    name: "no-deps-bags",
    summary: "a parameter or class that is a bag of dependencies",
    advice: "pass the collaborator a function needs, or import its module; never a bag of dependencies",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let typing = Typing::new(file);
    let types = typing.type_positions(ast, Model::Known(None), |node| {
        is_parameter_annotation(ast, node)
    });
    for function in ast.functions() {
        check_parameters(file, &typing, &types, function, found);
    }
    for node in ast.of_kind(NodeType::ClassDef) {
        check_class(file, node, found);
    }
}

fn is_parameter_annotation(ast: &Ast, node: NodeId) -> bool {
    ast.field(node) == Some(Field::Annotation)
        && ast
            .parent(node)
            .is_some_and(|parent| matches!(ast.kind(parent), NodeKind::Arg(_)))
}

fn check_parameters(
    file: &FileContext<'_>,
    typing: &Typing<'_>,
    types: &TypePositions,
    function: NodeId,
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    let subject = ast.dotted_name(function).unwrap_or_default();
    for parameter in parameters(ast, function) {
        let annotation = child_in(ast, parameter, Field::Annotation);
        let Some(annotation) = annotation.filter(|node| mentions_bag(ast, typing, types, *node))
        else {
            continue;
        };
        let NodeKind::Arg(arg) = ast.kind(parameter) else {
            continue;
        };
        let name = ast.identifier(arg.arg);
        let shown = written(ast, annotation);
        let message = format!("parameter {name}: {shown} is a deps bag");
        found.push_named(file, parameter, &subject, message);
    }
}

fn mentions_bag(ast: &Ast, typing: &Typing<'_>, types: &TypePositions, annotation: NodeId) -> bool {
    let mut waiting = vec![annotation];
    while let Some(node) = waiting.pop() {
        if is_bag(ast, node) || types.contains(node) && quotes_bag(ast, typing, node) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn is_bag(ast: &Ast, node: NodeId) -> bool {
    last_name(ast, node).is_some_and(|name| ends_in(&name, &PARAMETER_SUFFIXES))
}

fn ends_in(name: &str, suffixes: &[&str]) -> bool {
    suffixes.iter().any(|suffix| name.ends_with(suffix))
}

fn quotes_bag(ast: &Ast, typing: &Typing<'_>, node: NodeId) -> bool {
    if !text_holds(ast, node, &PARAMETER_SUFFIXES) {
        return false;
    }
    let mut quotes = false;
    typing.walk_quoted(node, &PARAMETER_SUFFIXES, |inner, node| {
        quotes |= is_bag(inner, node);
    });
    quotes
}

fn check_class(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = file.ast.kind(node) else {
        return;
    };
    let name = file.ast.identifier(*name);
    if !ends_in(&name, &CLASS_SUFFIXES) {
        return;
    }
    let subject = file.ast.dotted_name(node).unwrap_or_default();
    let message = format!("class {name} is a deps bag");
    found.push_named(file, node, &subject, message);
}
