use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{logger_calls, star_builtins, truthiness};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BLIND_EXCEPT: Rule = Rule {
    name: "blind-except",
    summary: "an except clause that catches Exception or BaseException",
    advice: "catch the specific exceptions",
    origin: Origin::Ruff("BLE001"),
    exempt_roles: &[],
    check: Check::File(check_blind_except),
};

fn check_blind_except(file: &FileContext<'_>, found: &mut Diagnostics) {
    for handler in file.ast.of_kind(NodeType::ExceptHandler) {
        let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, name, .. }) =
            file.ast.kind(handler)
        else {
            continue;
        };
        let Some((caught, range)) = type_.and_then(|type_| blind_exception(file, type_)) else {
            continue;
        };
        if !is_handled(file, handler, *name) {
            let message = format!("except catches {caught}, which is too broad");
            found.push_range(&file.place, range, message);
        }
    }
}

fn blind_exception(file: &FileContext<'_>, type_: NodeId) -> Option<(&'static str, TextRange)> {
    let mut waiting = vec![type_];
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = file.ast.kind(node) {
            waiting.extend(file.ast.list(*elts).iter().rev());
            continue;
        }
        let Some(name) = star_builtins::qualified_name(file, node) else {
            continue;
        };
        for caught in ["Exception", "BaseException"] {
            if name.is(&format!("builtins.{caught}")) {
                return Some((caught, file.ast.range(node)));
            }
        }
    }
    None
}

fn is_handled(file: &FileContext<'_>, handler: NodeId, name: Option<TextRange>) -> bool {
    let ast = file.ast;
    let caught = name.map(|name| ast.identifier(name));
    let is_caught = |node: Option<NodeId>| {
        let Some(NodeKind::Expr(Expr::Name { id, .. })) = node.map(|node| ast.kind(node)) else {
            return false;
        };
        caught.as_deref() == Some(&*ast.identifier(*id))
    };
    let mut waiting: Vec<NodeId> = ast
        .children(handler)
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .collect();
    while let Some(node) = waiting.pop() {
        let NodeKind::Stmt(statement) = ast.kind(node) else {
            waiting.extend(statements_of(ast, node));
            continue;
        };
        if let Stmt::Raise { exc, cause } = statement {
            if (exc.is_none() && cause.is_none()) || is_caught(*exc) || is_caught(*cause) {
                return true;
            }
        } else if let Stmt::Expr { value } = statement {
            if logs_the_exception(file, *value) {
                return true;
            }
        } else if !matches!(
            statement,
            Stmt::Try { .. }
                | Stmt::TryStar { .. }
                | Stmt::FunctionDef { .. }
                | Stmt::AsyncFunctionDef { .. }
                | Stmt::ClassDef { .. }
        ) {
            waiting.extend(statements_of(ast, node));
        }
    }
    false
}

fn statements_of(ast: &Ast, node: NodeId) -> impl Iterator<Item = NodeId> {
    ast.children(node).filter(|child| {
        matches!(
            ast.kind(*child),
            NodeKind::Stmt(_) | NodeKind::ExceptHandler(_) | NodeKind::MatchCase(_)
        )
    })
}

fn logs_the_exception(file: &FileContext<'_>, value: NodeId) -> bool {
    let ast = file.ast;
    let NodeKind::Expr(Expr::Call { func, keywords, .. }) = ast.kind(value) else {
        return false;
    };
    let with_traceback = || {
        ast.list(*keywords).iter().any(|keyword| {
            let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
                return false;
            };
            keyword
                .arg
                .is_some_and(|arg| ast.identifier(arg) == "exc_info")
                && truthiness::of(file, Place::file(keyword.value)) != Some(false)
        })
    };
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(*func) {
        let method = ast.identifier(*attr);
        return logger_calls::is_logger_method(&method)
            && (method == "exception" || with_traceback())
            && logger_calls::is_logger_candidate(file, *func);
    }
    if !matches!(ast.kind(*func), NodeKind::Expr(Expr::Name { .. })) {
        return false;
    }
    let name = logger_calls::name_of(file, *func);
    let method = name
        .as_ref()
        .filter(|name| name.is(&name.path))
        .and_then(|name| name.path.strip_prefix("logging."));
    method.is_some_and(|method| {
        logger_calls::is_logger_method(method) && (method == "exception" || with_traceback())
    })
}
