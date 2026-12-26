use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const FEATURES: &[&str] = &[
    "absolute_import",
    "annotations",
    "barry_as_FLUFL",
    "division",
    "generator_stop",
    "generators",
    "nested_scopes",
    "print_function",
    "unicode_literals",
    "with_statement",
];

pub(super) const LATE_FUTURE_IMPORT: Rule = Rule {
    name: "late-future-import",
    summary: "a __future__ import after other statements",
    advice: "move it to the top of the file",
    origin: Origin::Ruff("F404"),
    exempt_roles: &[],
    check: Check::File(late),
};

pub(super) const FUTURE_FEATURE_NOT_DEFINED: Rule = Rule {
    name: "future-feature-not-defined",
    summary: "a __future__ feature that does not exist",
    advice: "delete the import",
    origin: Origin::Ruff("F407"),
    exempt_roles: &[],
    check: Check::File(unknown),
};

fn future_imports(ast: &Ast) -> impl Iterator<Item = NodeId> + '_ {
    ast.of_kind(NodeType::ImportFrom)
        .filter(move |node| is_future(ast, *node))
}

fn is_future(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(Stmt::ImportFrom { module: Some(module), .. })
            if ast.identifier(*module) == "__future__"
    )
}

fn late(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut imports = future_imports(file.ast).peekable();
    if imports.peek().is_none() {
        return;
    }
    let end = opening_end(file.ast);
    for node in imports {
        if file.ast.range(node).start >= end {
            let message = "`from __future__` imports must be at the top of the file".to_owned();
            found.push(file, node, message);
        }
    }
}

fn opening_end(ast: &Ast) -> usize {
    let mut end = 0;
    for (at, statement) in ast.children(ast.root()).enumerate() {
        let is_docstring = at == 0
            && matches!(
                ast.kind(statement),
                NodeKind::Stmt(Stmt::Expr { value })
                    if matches!(ast.constant(*value), Some(Constant::Text(_)))
            );
        if !is_docstring && !is_future(ast, statement) {
            break;
        }
        end = ast.range(statement).end;
    }
    end
}

fn unknown(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in future_imports(ast) {
        for child in ast.children(node) {
            let NodeKind::Alias(alias) = ast.kind(child) else {
                continue;
            };
            let name = ast.identifier(alias.name);
            if !FEATURES.contains(&name.as_ref()) {
                let message = format!("future feature `{name}` is not defined");
                found.push(file, child, message);
            }
        }
    }
}
