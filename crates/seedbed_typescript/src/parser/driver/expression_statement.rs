use super::{Frame, Reply, StatementFrame, Step, arrow_probe, cursor, failed, jump_value};
use super::{paren_arrow, yield_expression};
use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, Token, TokenKind};

fn allowed(kind: TokenKind) -> bool {
    !matches!(
        kind,
        TokenKind::LeftBrace | TokenKind::KwFunction | TokenKind::KwClass | TokenKind::At
    )
}

fn lead(src: Input<'_, '_>, mode: Mode, ctx: Context, first: &Token) -> bool {
    allowed(first.kind)
        && yield_expression::expression_start(src, mode, ctx.allow_in, first)
        && !(arrow_probe::name(ctx, first.kind) && paren_arrow::colon(src, mode, first.span.stop))
}

pub(super) fn start(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    let first = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !lead(src, mode, q.context, &first) {
        return failed(ParseError::Miss);
    }
    let child = Request {
        context: Context {
            allow_in: true,
            ..q.context
        },
        ..q
    };
    Step::Call(
        Rule::Node(NodeRule::Expression),
        child,
        Frame::Statements(StatementFrame::Expression(q)),
    )
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, q: Request, reply: Reply) -> Step {
    let Ok(value) = reply else {
        return Step::Done(reply);
    };
    match cursor::unpack(&value) {
        Some(item) => jump_value::finish(
            src,
            state,
            Request {
                pos: item.stop,
                ..q
            },
            item.node.span.start,
            Kind::ExpressionStatement(item.node.id),
        ),
        None => Step::Done(Ok(value)),
    }
}
