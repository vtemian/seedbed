use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DOT_FORMAT_IN_EXCEPTION: Rule = Rule {
    name: "dot-format-in-exception",
    summary: "a .format() call written inside an exception",
    advice: "assign the message to a variable first",
    origin: Origin::Ruff("EM103"),
    exempt_roles: &[],
    check: Check::File(check_dot_format),
};

pub(super) const F_STRING_IN_EXCEPTION: Rule = Rule {
    name: "f-string-in-exception",
    summary: "an f-string written inside an exception",
    advice: "assign the message to a variable first",
    origin: Origin::Ruff("EM102"),
    exempt_roles: &[],
    check: Check::File(check_f_string),
};

pub(super) const RAW_STRING_IN_EXCEPTION: Rule = Rule {
    name: "raw-string-in-exception",
    summary: "a string literal written inside an exception",
    advice: "assign the message to a variable first",
    origin: Origin::Ruff("EM101"),
    exempt_roles: &[],
    check: Check::File(check_raw_string),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Message {
    Raw,
    Formatted,
    DotFormat,
}

fn check_dot_format(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "exception message is a .format() call; assign it to a variable first";
    check(file, (Message::DotFormat, message), found);
}

fn check_f_string(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "exception message is an f-string; assign it to a variable first";
    check(file, (Message::Formatted, message), found);
}

fn check_raw_string(file: &FileContext<'_>, found: &mut Diagnostics) {
    let message = "exception message is a string literal; assign it to a variable first";
    check(file, (Message::Raw, message), found);
}

fn check(file: &FileContext<'_>, (wanted, message): (Message, &str), found: &mut Diagnostics) {
    let ast = file.ast;
    for raise in ast.of_kind(NodeType::Raise) {
        let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = ast.kind(raise) else {
            continue;
        };
        let NodeKind::Expr(Expr::Call { func, args, .. }) = ast.kind(*exc) else {
            continue;
        };
        let Some(first) = ast.list(*args).first() else {
            continue;
        };
        if written(file, *first) == Some(wanted)
            && !typing_places::is_typing(file, Place::file(*func), "cast")
        {
            found.push(file, *first, message.to_owned());
        }
    }
}

fn written(file: &FileContext<'_>, node: NodeId) -> Option<Message> {
    let ast = file.ast;
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return None;
    };
    if let Expr::Constant { value, .. } = expression {
        return matches!(value.kind, LiteralKind::Str | LiteralKind::Bytes).then_some(Message::Raw);
    }
    if matches!(expression, Expr::JoinedStr { .. }) {
        return Some(Message::Formatted);
    }
    let Expr::Call { func, .. } = expression else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    let is_literal = matches!(ast.kind(*value), NodeKind::Expr(Expr::Constant { .. }));
    (is_literal && ast.identifier(*attr) == "format").then_some(Message::DotFormat)
}
