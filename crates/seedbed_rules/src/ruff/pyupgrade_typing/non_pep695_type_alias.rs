use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Constant, NodeType};
use seedbed_python_semantic::Place;

use super::type_vars::{self, Kind, Referenced, TypeVar};
use crate::diagnostic::Diagnostics;
use crate::ruff::{target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_PEP695_TYPE_ALIAS: Rule = Rule {
    name: "non-pep695-type-alias",
    summary: "a type alias declared without the type statement",
    advice: "use the type statement",
    origin: Origin::Ruff("UP040"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 12) {
        return;
    }
    for statement in file.ast.of_kind(NodeType::AnnAssign) {
        check_annotated(file, statement, found);
    }
    for statement in file.ast.of_kind(NodeType::Assign) {
        check_call(file, statement, found);
    }
}

fn check_annotated(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::AnnAssign {
        target,
        annotation,
        value: Some(value),
        ..
    }) = ast.kind(statement)
    else {
        return;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target) else {
        return;
    };
    let names = file.semantic.qualified_names(ast, Place::file(*annotation));
    let is_alias = names
        .last()
        .is_some_and(|name| typing_places::typing_member(name) == Some("TypeAlias"));
    if !is_alias {
        return;
    }
    let mut referenced = Referenced::new();
    referenced.read(file, (*value, ast.range(statement).start));
    referenced.keep_first_of_each_name();
    if type_vars::is_supported(&referenced.variables) {
        let name = ast.identifier(*id);
        let message = format!(
            "type alias `{name}` uses `TypeAlias` annotation instead of the `type` keyword"
        );
        found.push(file, statement, message);
    }
}

fn check_call(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(statement) else {
        return;
    };
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(*value)
    else {
        return;
    };
    let [target] = ast.list(*targets) else {
        return;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target) else {
        return;
    };
    let [name, _] = ast.list(*args) else {
        return;
    };
    let written = ast.identifier(*id);
    let matches_name =
        matches!(ast.constant(*name), Some(Constant::Text(text)) if *text == *written);
    if !matches_name || !typing_places::is_typing(file, Place::file(*func), "TypeAliasType") {
        return;
    }
    let before = ast.range(statement).start;
    let Some(variables) = type_parameters(file, ast.list(*keywords), before) else {
        return;
    };
    if type_vars::is_supported(&variables) {
        let message = format!(
            "type alias `{written}` uses `TypeAliasType` assignment instead of the `type` keyword"
        );
        found.push(file, statement, message);
    }
}

fn type_parameters<'file>(
    file: &FileContext<'file>,
    keywords: &[NodeId],
    before: usize,
) -> Option<Vec<TypeVar<'file>>> {
    let ast: &'file seedbed_python_ast::Ast = file.ast;
    let [keyword] = keywords else {
        return keywords.is_empty().then(Vec::new);
    };
    let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
        return None;
    };
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(keyword.value) else {
        return None;
    };
    if ast.identifier(keyword.arg?) != "type_params" {
        return None;
    }
    ast.list(*elts)
        .iter()
        .map(|element| {
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*element) else {
                return None;
            };
            let unknown = TypeVar {
                name: ast.text(*id),
                kind: Kind::Variable,
                restricted: false,
                defaulted: false,
            };
            Some(type_vars::type_var(file, *element, before).unwrap_or(unknown))
        })
        .collect()
}
