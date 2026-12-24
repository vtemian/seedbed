use super::{
    Frame, Reply, Step, TypeFrame, cursor, failed, list, pending, publish, type_ahead, type_close,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, NodeId, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{DelimitedRule, NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Lead {
    q: Request,
    saved: usize,
    keyword: Span,
}

fn named(kind: TokenKind) -> bool {
    kind == TokenKind::KwThis || kind == TokenKind::KwNew
}

fn starts(src: Input<'_>, mode: Mode, ctx: Context, item: &Token) -> bool {
    if item.kind == TokenKind::RightParen {
        return false;
    }
    if item.kind == TokenKind::LeftParen {
        return type_ahead::ahead(src, mode, ctx, item);
    }
    type_ahead::starts(src, mode, ctx, item, true)
}

fn typed(q: Request) -> Step {
    Step::Call(Rule::Node(NodeRule::JsdocParameterType), q, Frame::Forward)
}

pub(super) fn parameter(src: Input<'_>, mode: Mode, q: Request) -> Step {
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

pub(super) fn parameters(src: Input<'_>, state: &mut Parser, q: Request) -> Step {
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

fn close(src: Input<'_>, state: &mut Parser, head: list::Head) -> Step {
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

pub(super) fn after_item(
    src: Input<'_>,
    state: &mut Parser,
    head: list::Head,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => close(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn parens(src: Input<'_>, mode: Mode, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t.kind == TokenKind::LeftParen,
        Err(_) => false,
    }
}

fn reference(state: &mut Parser, context: Context, item: Token) -> Step {
    let span = item.span;
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    publish(
        state,
        Node {
            span,
            context,
            kind: Kind::JsDocFunctionReference,
        },
    )
}

pub(super) fn start(src: Input<'_>, state: &mut Parser, q: Request) -> Step {
    let item = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::KwFunction {
        return failed(ParseError::Miss);
    }
    if !parens(src, state.mode, item.span.stop) {
        return reference(state, q.context, item);
    }
    if invalid_escape(q.context, item.flags) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let lead = Lead {
        q,
        saved: state.log.checkpoint(),
        keyword: item.span,
    };
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    Step::Call(
        Rule::Delimited(DelimitedRule::JsdocParameters),
        Request {
            pos: lead.keyword.stop,
            ..q
        },
        Frame::Types(TypeFrame::DocSignature(lead)),
    )
}

fn finish(
    state: &mut Parser,
    lead: Lead,
    items: Items,
    stop: usize,
    result: Option<NodeId>,
) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: lead.keyword.start,
                stop,
            },
            context: lead.q.context,
            kind: Kind::JsDocFunctionType(items, result),
        },
    )
}

pub(super) fn after_result(
    state: &mut Parser,
    lead: Lead,
    items: Items,
    stop: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => finish(state, lead, items, item.stop, Some(item.node.id)),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => finish(state, lead, items, stop, None),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn result(src: Input<'_>, state: &mut Parser, lead: Lead, items: Items, pos: usize) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Colon {
        return finish(state, lead, items, pos, None);
    }
    Step::Call(
        Rule::Node(NodeRule::SignatureReturn),
        Request { pos, ..lead.q },
        Frame::Types(TypeFrame::DocResult(lead, items, pos)),
    )
}

pub(super) fn after_parameters(
    src: Input<'_>,
    state: &mut Parser,
    lead: Lead,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, items)) => result(src, state, lead, items, span.stop),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: lead.keyword.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const FUNCTION: Rule = Rule::Node(NodeRule::JsdocFunctionType);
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
    fn only_a_following_open_parenthesis_makes_a_signature() {
        for text in [" function", " function /*", r" fu\u006ection @"] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(p)) =
                probe_incremental(text.as_bytes(), &mut s, request(1, false), FUNCTION)
            else {
                panic!("expected a function reference")
            };
            let n = s.node(p.id).unwrap();
            assert!(matches!(n.kind, Kind::JsDocFunctionReference));
            assert_eq!(p.span.start, 1);
            assert_eq!(s.log.checkpoint(), 1);
            assert_eq!(s.log.token(0).unwrap().span.stop, p.span.stop);
        }
    }

    #[test]
    fn signature_validates_the_escape_before_calling_the_list() {
        let text = br" fu\u006ection ()";
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(text, &mut s, request(1, false), FUNCTION),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 1 }))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(text, &mut s, request(3, true), FUNCTION),
            Ok(Value::Node(_))
        ));
    }

    #[test]
    fn empty_items_keep_the_inner_cursor_and_the_return_is_optional() {
        for (mode, text) in [
            (Mode::Ts, " function( )"),
            (Mode::Tsx, " function( ):number"),
        ] {
            let mut s = Parser::empty(mode);
            let value = probe_incremental(text.as_bytes(), &mut s, request(32, false), FUNCTION);
            let Ok(Value::Node(n)) = value else {
                panic!("expected a signature")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            let node = s.node(n.id).unwrap();
            let Kind::JsDocFunctionType(items, result) = &node.kind else {
                panic!("expected a JSDoc function")
            };
            assert!(node.context.yield_context && node.context.await_context);
            assert!(items.values.is_empty() && !items.trailing_comma);
            assert_eq!((items.span.start, items.span.stop), (10, 10));
            if let Some(id) = result {
                let child = s.node(*id).unwrap();
                assert!(matches!(child.kind, Kind::KeywordType(TokenKind::KwNumber)));
                assert!(!child.context.yield_context && !child.context.await_context);
            } else {
                assert!(!text.contains(':'));
            }
            assert_eq!(s.log.checkpoint(), if text.contains(':') { 5 } else { 3 });
        }
    }

    #[test]
    fn a_recovered_return_type_ends_the_signature_at_the_consumed_cursor() {
        for mode in [Mode::Ts, Mode::Tsx] {
            for text in [" function(): .name", " function( ): /*π*/ .𐐀"] {
                check_recovered_return(mode, text);
            }
        }
    }

    fn check_recovered_return(mode: Mode, text: &str) {
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(p)) =
            probe_incremental(text.as_bytes(), &mut s, request(64, true), FUNCTION)
        else {
            panic!("expected a signature at the recovered cursor")
        };
        let Kind::JsDocFunctionType(_, Some(id)) = s.node(p.id).unwrap().kind else {
            panic!("expected a return type")
        };
        let child = s.node(id).unwrap();
        let pos = text.find(':').unwrap() + 1;
        assert_eq!((p.span.start, p.span.stop), (1, text.len()));
        assert!(matches!(child.kind, Kind::MissingTypeReference));
        assert_eq!((child.span.start, child.span.stop), (pos, pos));
        assert!(!child.context.yield_context && !child.context.await_context);
        assert_eq!(s.log.checkpoint(), 6);
        assert_eq!(s.log.token(5).unwrap().span.stop, text.len());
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

    #[test]
    fn unavailable_parameters_rewind_the_whole_signature() {
        for text in ["p function(new: T)", "p function(...number)"] {
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(32, false);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(text.as_bytes(), &mut s, q, name).is_ok());
            q.pos = 1;
            let result = probe_incremental(text.as_bytes(), &mut s, q, FUNCTION);
            assert!(matches!(
                result,
                Err(StageError::Pending(Rule::Node(
                    NodeRule::JsdocParameterType
                )))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert!(s.log.token(1).is_none());
        }
    }
}
