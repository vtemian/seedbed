use super::{Frame, Reply, Step, failed};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Level {
    Multiplicative,
    Additive,
    Shift,
    Equality,
    BitwiseAnd,
    BitwiseXor,
    BitwiseOr,
    LogicalAnd,
    LogicalOr,
    Expression,
}

pub(super) struct Head {
    level: Level,
    saved: usize,
    depth: usize,
    context: Context,
}

pub(super) struct Prefix {
    head: Head,
    left: Parsed,
    operator: Parsed,
}

fn operand(level: Level) -> NodeRule {
    match level {
        Level::Multiplicative => NodeRule::ExponentiationExpression,
        Level::Additive => NodeRule::Multiplicative,
        Level::Shift => NodeRule::Additive,
        Level::Equality => NodeRule::Relational,
        Level::BitwiseAnd => NodeRule::Equality,
        Level::BitwiseXor => NodeRule::BitwiseAnd,
        Level::BitwiseOr => NodeRule::BitwiseXor,
        Level::LogicalAnd => NodeRule::BitwiseOr,
        Level::LogicalOr => NodeRule::LogicalAnd,
        Level::Expression => NodeRule::AssignmentExpression,
    }
}

fn accepts(level: Level, kind: TokenKind) -> bool {
    match level {
        Level::Multiplicative => matches!(
            kind,
            TokenKind::Star | TokenKind::Slash | TokenKind::Percent
        ),
        Level::Additive => matches!(kind, TokenKind::Plus | TokenKind::Minus),
        Level::Shift => matches!(
            kind,
            TokenKind::LeftShift | TokenKind::RightShift | TokenKind::UnsignedRightShift
        ),
        Level::Equality => matches!(
            kind,
            TokenKind::EqualEqual
                | TokenKind::NotEqual
                | TokenKind::StrictEqual
                | TokenKind::StrictNotEqual
        ),
        Level::BitwiseAnd => matches!(kind, TokenKind::Ampersand),
        Level::BitwiseXor => matches!(kind, TokenKind::Caret),
        Level::BitwiseOr => matches!(kind, TokenKind::Bar),
        Level::LogicalAnd => matches!(kind, TokenKind::LogicalAnd),
        Level::LogicalOr => matches!(kind, TokenKind::LogicalOr | TokenKind::Nullish),
        Level::Expression => matches!(kind, TokenKind::Comma),
    }
}

fn scope(level: Level, ctx: Context) -> Context {
    if matches!(level, Level::Expression) {
        Context {
            decorator: false,
            ..ctx
        }
    } else {
        ctx
    }
}

pub(super) fn start(state: &Parser, inner: Request, level: Level) -> Step {
    let context = scope(level, inner.context);
    let head = Head {
        level,
        saved: state.log.checkpoint(),
        depth: inner.depth,
        context,
    };
    Step::Call(
        Rule::Node(operand(level)),
        Request { context, ..inner },
        Frame::BinaryFirst(head),
    )
}

fn tail(src: &[u8], state: &mut Parser, head: Head, left: Parsed) -> Step {
    let item = match scan(src, left.span.stop, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let kind = item.kind;
    if !accepts(head.level, kind) {
        return Step::Done(Ok(Value::Node(left)));
    }
    let operator = match record(state, head.context, item, Kind::Operator(kind)) {
        Ok(op) => op,
        Err(e) => return failed(e),
    };
    let child = Request {
        pos: operator.span.stop,
        depth: head.depth,
        context: head.context,
    };
    Step::Call(
        Rule::Node(operand(head.level)),
        child,
        Frame::BinaryRight(Prefix {
            head,
            left,
            operator,
        }),
    )
}

pub(super) fn first(src: &[u8], state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(left)) => tail(src, state, head, left),
        other => Step::Done(other),
    }
}

pub(super) fn right(src: &[u8], state: &mut Parser, prefix: Prefix, reply: Reply) -> Step {
    let value = match reply {
        Ok(Value::Node(value)) => value,
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError {
                offset: prefix.operator.span.stop,
            });
        }
        Err(StageError::Pending(target)) => {
            state.log.rewind(prefix.head.saved);
            return Step::Done(Err(StageError::Pending(target)));
        }
        other => return Step::Done(other),
    };
    let node = Node {
        span: Span {
            start: prefix.left.span.start,
            stop: value.span.stop,
        },
        context: prefix.head.context,
        kind: Kind::BinaryExpression(prefix.left.id, prefix.operator.id, value.id),
    };
    match state.push(node) {
        Ok(left) => tail(src, state, prefix.head, left),
        Err(e) => failed(e),
    }
}
