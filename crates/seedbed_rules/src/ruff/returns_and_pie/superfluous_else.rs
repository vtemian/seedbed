use seedbed_python::{NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain;
use crate::ruff::returns_and_pie::function::{self, Surveys};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Return,
    Raise,
    Continue,
    Break,
}

pub(super) const SUPERFLUOUS_ELSE_RETURN: Rule = Rule {
    name: "superfluous-else-return",
    summary: "else or elif after return",
    advice: "drop the branch keyword and dedent",
    origin: Origin::Ruff("RET505"),
    exempt_roles: &[],
    check: Check::File(|file, found| check(file, Exit::Return, found)),
};

pub(super) const SUPERFLUOUS_ELSE_RAISE: Rule = Rule {
    name: "superfluous-else-raise",
    summary: "else or elif after raise",
    advice: "drop the branch keyword and dedent",
    origin: Origin::Ruff("RET506"),
    exempt_roles: &[],
    check: Check::File(|file, found| check(file, Exit::Raise, found)),
};

pub(super) const SUPERFLUOUS_ELSE_CONTINUE: Rule = Rule {
    name: "superfluous-else-continue",
    summary: "else or elif after continue",
    advice: "drop the branch keyword and dedent",
    origin: Origin::Ruff("RET507"),
    exempt_roles: &[],
    check: Check::File(|file, found| check(file, Exit::Continue, found)),
};

pub(super) const SUPERFLUOUS_ELSE_BREAK: Rule = Rule {
    name: "superfluous-else-break",
    summary: "else or elif after break",
    advice: "drop the branch keyword and dedent",
    origin: Origin::Ruff("RET508"),
    exempt_roles: &[],
    check: Check::File(|file, found| check(file, Exit::Break, found)),
};

fn check(file: &FileContext<'_>, wanted: Exit, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut surveys = Surveys::default();
    for node in ast.of_kind(NodeType::If) {
        let NodeKind::Stmt(Stmt::If { body, orelse, .. }) = ast.kind(node) else {
            continue;
        };
        let (body, orelse) = (ast.list(*body), ast.list(*orelse));
        let Some(first) = orelse.first() else {
            continue;
        };
        if body.iter().find_map(|child| exit_of(ast, *child)) != Some(wanted)
            || if_chain::is_elif(ast, node)
        {
            continue;
        }
        let Some(owner) = function::owner(ast, node) else {
            continue;
        };
        if surveys.of(ast, owner).is_none() {
            continue;
        }
        let is_elif = orelse.len() == 1 && if_chain::is_elif(ast, *first);
        let keyword = if is_elif {
            Some(ast.range(*first))
        } else {
            body.last().and_then(|last| else_after(ast, *last))
        };
        if let Some(range) = keyword {
            let branch = if is_elif { "elif" } else { "else" };
            let message = format!("unnecessary {branch} after {}", word(wanted));
            found.push_range(&file.place, range, message);
        }
    }
}

fn exit_of(ast: &Ast, node: NodeId) -> Option<Exit> {
    let NodeKind::Stmt(statement) = ast.kind(node) else {
        return None;
    };
    [
        (matches!(statement, Stmt::Return { .. }), Exit::Return),
        (matches!(statement, Stmt::Raise { .. }), Exit::Raise),
        (matches!(statement, Stmt::Continue), Exit::Continue),
        (matches!(statement, Stmt::Break), Exit::Break),
    ]
    .into_iter()
    .find_map(|(is_exit, exit)| is_exit.then_some(exit))
}

fn word(exit: Exit) -> &'static str {
    match exit {
        Exit::Return => "return",
        Exit::Raise => "raise",
        Exit::Continue => "continue",
        Exit::Break => "break",
    }
}

fn else_after(ast: &Ast, last: NodeId) -> Option<TextRange> {
    let end = ast.range(last).end;
    let tokens = ast.tokens();
    let after = tokens.partition_point(|token| token.range.start < end);
    tokens[after..]
        .iter()
        .find(|token| token.kind == TokenKind::KwElse)
        .map(|token| token.range)
}
