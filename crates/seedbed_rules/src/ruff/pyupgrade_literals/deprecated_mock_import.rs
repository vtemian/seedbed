use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::{seen_module, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const MESSAGE: &str = "mock is deprecated, use unittest.mock";

pub(super) const DEPRECATED_MOCK_IMPORT: Rule = Rule {
    name: "deprecated-mock-import",
    summary: "an import of the mock backport",
    advice: "import from unittest.mock",
    origin: Origin::Ruff("UP026"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        check_import(file, statement, found);
    }
    for site in sites::of_kind(file, NodeType::Attribute) {
        let NodeKind::Expr(Expr::Attribute { value, .. }) = site.ast.kind(site.node) else {
            continue;
        };
        if is_mock_mock(site.ast, *value) && seen_module::is_seen(file, site, "mock") {
            found.push_range(&file.place, site.range(*value), MESSAGE.to_owned());
        }
    }
}

fn check_import(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    if let NodeKind::Stmt(Stmt::Import { .. }) = ast.kind(statement) {
        for alias in ast.children(statement) {
            if is_mock_alias(ast, alias) {
                found.push(file, alias, MESSAGE.to_owned());
            }
        }
    }
    if let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(module),
        level,
        ..
    }) = ast.kind(statement)
        && level.unwrap_or_default() == 0
        && ast.identifier(*module) == "mock"
    {
        found.push(file, statement, MESSAGE.to_owned());
    }
}

fn is_mock_alias(ast: &Ast, alias: NodeId) -> bool {
    matches!(
        ast.kind(alias),
        NodeKind::Alias(alias)
            if matches!(ast.identifier(alias.name).as_ref(), "mock" | "mock.mock")
    )
}

fn is_mock_mock(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) else {
        return false;
    };
    ast.identifier(*attr) == "mock"
        && matches!(
            ast.kind(*value),
            NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "mock"
        )
}
