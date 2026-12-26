use seedbed_project::PythonVersion;
use seedbed_python::{NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant};

use crate::run::{self, FileContext};

pub(super) fn targets(file: &FileContext<'_>, minor: u32) -> bool {
    let lowest = PythonVersion { major: 3, minor };
    file.config.target.is_some_and(|target| target >= lowest)
}

pub(super) fn is_stub(file: &FileContext<'_>) -> bool {
    run::is_stub(file.place.path)
}

pub(super) fn has_future_annotations(ast: &Ast) -> bool {
    for statement in ast.children(ast.root()) {
        if let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement)
            && matches!(ast.constant(*value), Some(Constant::Text(_)))
        {
            continue;
        }
        let NodeKind::Stmt(Stmt::ImportFrom { module, .. }) = ast.kind(statement) else {
            return false;
        };
        if module.is_some_and(|module| ast.identifier(module) == "__future__")
            && imports_annotations(ast, statement)
        {
            return true;
        }
    }
    false
}

fn imports_annotations(ast: &Ast, statement: seedbed_python::NodeId) -> bool {
    ast.children(statement).any(|alias| {
        matches!(
            ast.kind(alias),
            NodeKind::Alias(alias) if ast.identifier(alias.name) == "annotations"
        )
    })
}

pub(super) fn defers_annotations(file: &FileContext<'_>) -> bool {
    is_stub(file) || targets(file, 14) || has_future_annotations(file.ast)
}
