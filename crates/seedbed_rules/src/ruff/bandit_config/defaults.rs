use seedbed_python::{NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_config::network::insecure_protocol;
use crate::run::FileContext;

pub(super) fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for function in ast.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef]) {
        let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
            ast.kind(function)
        else {
            continue;
        };
        let NodeKind::Arguments(arguments) = ast.kind(*args) else {
            continue;
        };
        let keyword_defaults = ast.optional_list(arguments.kw_defaults).iter().flatten();
        for default in ast.list(arguments.defaults).iter().chain(keyword_defaults) {
            if let Some(protocol) = insecure_protocol(ast, *default) {
                let message =
                    format!("argument default set to insecure SSL protocol: `{protocol}`");
                found.push(file, *default, message);
            }
        }
    }
}
