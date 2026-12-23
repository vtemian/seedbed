use super::{Frame, Reply, Step, TypeFrame, failed, list, pending, type_ahead, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::token::{Goal, Mode, Token, TokenKind};

fn named(kind: TokenKind) -> bool {
    kind == TokenKind::KwThis || kind == TokenKind::KwNew
}

fn starts(src: &[u8], mode: Mode, ctx: Context, item: &Token) -> bool {
    if item.kind == TokenKind::RightParen {
        return false;
    }
    if item.kind == TokenKind::LeftParen {
        return type_ahead::ahead(src, mode, ctx, item);
    }
    type_ahead::starts(src, ctx, item, true)
}

fn typed(q: Request) -> Step {
    Step::Call(Rule::Node(NodeRule::JsdocParameterType), q, Frame::Forward)
}

pub(super) fn parameter(src: &[u8], mode: Mode, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if named(item.kind) {
        let colon = match scan(src, item.span.stop, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if colon.kind != TokenKind::Colon {
            return failed(ParseError::SyntaxError {
                offset: colon.span.start,
            });
        }
        return typed(Request {
            pos: colon.span.stop,
            ..q
        });
    }
    if starts(src, mode, q.context, &item) {
        typed(q)
    } else {
        failed(ParseError::Miss)
    }
}

pub(super) fn parameters(src: &[u8], state: &mut Parser, q: Request) -> Step {
    let left = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    let head = list::begin(state.log.checkpoint(), q, left.span);
    let entry = Request {
        pos: left.span.stop,
        depth: q.depth,
        context: Context {
            yield_context: false,
            await_context: false,
            ..q.context
        },
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::JsdocParameter),
        entry,
        Frame::Types(TypeFrame::DocList(head)),
    )
}

fn close(src: &[u8], state: &mut Parser, head: list::Head) -> Step {
    let stop = match type_close::read(
        src,
        state,
        head.items.span.stop,
        TokenKind::RightParen,
        head.context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    let span = Span {
        start: head.start,
        stop,
    };
    Step::Done(Ok(Value::Delimited(span, head.items)))
}

pub(super) fn after_item(src: &[u8], state: &mut Parser, head: list::Head, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, LexError, Mode, NodeRule, ParseError, Rule};

    const PARAMETERS: Rule = Rule::Delimited(DelimitedRule::JsdocParameters);
    const PARAMETER: Rule = Rule::Node(NodeRule::JsdocParameter);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                yield_context: true,
                await_context: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn initial_slot_costs_depth_and_a_missing_closer_requires_a_probe() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"()", &mut s, request(1, false), PARAMETERS),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"(  ,", &mut s, request(2, false), PARAMETERS),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 3 }))
        ));
        assert!(matches!(
            probe_incremental(b"(  ,", &mut s, request(2, true), PARAMETERS),
            Ok(Value::Delimited(span, _)) if span.stop == 1
        ));
    }

    #[test]
    fn named_parameters_require_a_colon_and_grouped_starts_probe_the_inner_token() {
        let mut s = Parser::empty(Mode::Tsx);
        for src in ["this x", "new /*x*/ )"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, false), PARAMETER),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == src.len() - 1
            ));
        }
        assert!(matches!(
            probe_incremental(b"this /*", &mut s, request(1, false), PARAMETER),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 7 }
            )))
        ));
        for text in [")", ",", "-x", "(+x"] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1, false), PARAMETER),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        for text in ["this:T", "new:T", "number", "-1", "((x)", "@", "module:x"] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(1, false), PARAMETER),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
    }
}
