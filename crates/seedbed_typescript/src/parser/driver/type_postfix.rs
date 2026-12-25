use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, type_ahead, type_close};
use crate::error::{LexError, ParseError};
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    inner: Request,
    saved: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Prefix {
    head: Head,
    left: Parsed,
}

enum Form {
    Array,
    Index,
    Nullable,
    NonNullable,
}

fn follows(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    pos: usize,
    question: bool,
) -> Result<bool, LexError> {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(next) => Ok(type_ahead::ahead(src, mode, context, &next)),
        Err(e) => {
            if question {
                Ok(type_ahead::malformed(src, mode, pos, e, false))
            } else {
                Err(e)
            }
        }
    }
}

fn route(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    item: &Token,
) -> Result<Option<Form>, LexError> {
    if item.preceding_line_break() {
        return Ok(None);
    }
    if item.kind == TokenKind::Bang {
        return Ok(Some(Form::NonNullable));
    }
    if item.kind == TokenKind::Question {
        return match follows(src, mode, context, item.span.stop, true) {
            Ok(true) => Ok(None),
            Ok(false) => Ok(Some(Form::Nullable)),
            Err(e) => Err(e),
        };
    }
    if item.kind == TokenKind::LeftBracket {
        return match follows(src, mode, context, item.span.stop, false) {
            Ok(true) => Ok(Some(Form::Index)),
            Ok(false) => Ok(Some(Form::Array)),
            Err(e) => Err(e),
        };
    }
    Ok(None)
}

fn append(
    state: &mut Parser,
    prefix: Prefix,
    stop: usize,
    kind: Kind,
) -> Result<Parsed, ParseError> {
    state.push(Node {
        span: Span {
            start: prefix.left.span.start,
            stop,
        },
        context: prefix.head.inner.context,
        kind,
    })
}

fn bracket(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    pos: usize,
    index: Option<Parsed>,
) -> Result<Parsed, ParseError> {
    let probe = prefix.head.inner.context.type_probe;
    let stop = type_close::read(src, state, pos, TokenKind::RightBracket, probe)?;
    let kind = match index {
        Some(i) => Kind::IndexedAccessType(prefix.left.id, i.id),
        None => Kind::ArrayType(prefix.left.id),
    };
    append(state, prefix, stop, kind)
}

fn tail(src: Input<'_, '_>, state: &mut Parser, head: Head, mut read: cursor::Read) -> Step {
    loop {
        let left = read.node;
        let item = match scan(src, read.stop, Goal::Normal, state.mode) {
            Ok(t) => t,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        let form = match route(src, state.mode, head.inner.context, &item) {
            Ok(Some(form)) => form,
            Ok(None) => return cursor::done(read),
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        let pos = item.span.stop;
        if let Err(e) = state.log.push(item) {
            return failed(e);
        }
        let prefix = Prefix { head, left };
        let result = match form {
            Form::Index => {
                return Step::Call(
                    Rule::Node(NodeRule::Type),
                    Request { pos, ..head.inner },
                    Frame::Types(Box::new(TypeFrame::Index(prefix, pos))),
                );
            }
            Form::Array => bracket(src, state, prefix, pos, None),
            Form::Nullable => append(state, prefix, pos, Kind::JsDocNullableType(left.id, true)),
            Form::NonNullable => append(
                state,
                prefix,
                pos,
                Kind::JsDocNonNullableType(left.id, true),
            ),
        };
        match result {
            Ok(node) => {
                read = cursor::Read {
                    node,
                    stop: node.span.stop,
                };
            }
            Err(e) => return failed(e),
        }
    }
}

pub(super) fn after_index(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(index) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            match bracket(src, state, prefix, index.stop, Some(index.node)) {
                Ok(node) => tail(
                    src,
                    state,
                    prefix.head,
                    cursor::Read {
                        node,
                        stop: node.span.stop,
                    },
                ),
                Err(e) => failed(e),
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other @ Err(_) => Step::Done(other),
    }
}

pub(super) fn after_head(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => tail(src, state, head, item),
            None => Step::Done(Ok(value)),
        },
        other @ Err(_) => Step::Done(other),
    }
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    let head = Head {
        inner,
        saved: state.log.checkpoint(),
    };
    Step::Call(
        Rule::Node(NodeRule::PrimaryType),
        inner,
        Frame::Types(Box::new(TypeFrame::Postfix(head))),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{
        Frame, Step, enter_plain as enter, probe_incremental, resume_plain as resume,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const POSTFIX: Rule = Rule::Node(NodeRule::PostfixType);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                allow_conditional_type: false,
                await_context: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn postfix_after_a_recovered_name_starts_at_its_consumed_cursor() {
        let mut q = request(64);
        q.context.type_probe = true;
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" .x", &mut s, q, POSTFIX),
            Ok(Value::At(n, 3)) if n.span.stop == 0
        ));
        let Ok(Value::Node(n)) = probe_incremental(b" .x[]", &mut s, q, POSTFIX) else {
            panic!("expected an array suffix")
        };
        assert_eq!(n.span.stop, 5);
        let Kind::ArrayType(left) = s.node(n.id).unwrap().kind else {
            panic!("expected an array type")
        };
        assert_eq!(s.node(left).unwrap().span.stop, 0);
    }

    #[test]
    fn postfix_series_spends_depth_once_and_keeps_each_span() {
        let src = b" number![]?";
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(src, &mut s, request(2), POSTFIX),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(3), POSTFIX) else {
                panic!("expected postfix type")
            };
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            let Kind::JsDocNullableType(array, true) = s.node(n.id).unwrap().kind else {
                panic!("expected final nullable")
            };
            let array = s.node(array).unwrap();
            assert_eq!((array.span.start, array.span.stop), (1, 10));
            let Kind::ArrayType(inner) = array.kind else {
                panic!("expected array")
            };
            let inner = s.node(inner).unwrap();
            assert_eq!(inner.span.stop, 8);
            assert!(inner.context.await_context && !inner.context.allow_conditional_type);
            assert!(matches!(inner.kind, Kind::JsDocNonNullableType(_, true)));
            assert_eq!(s.log.checkpoint(), 5);
        }
    }

    #[test]
    fn line_break_and_type_lookahead_leave_the_next_token_unconsumed() {
        for text in [
            "number /*\n*/ !",
            "number\r[]",
            "number? string",
            "number? ((T))",
            "number? 0x",
            "number? -1",
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(3), POSTFIX)
            else {
                panic!("expected number")
            };
            assert_eq!(n.span.stop, 6);
            assert_eq!(s.log.checkpoint(), 1);
        }
    }

    #[test]
    fn probe_can_insert_a_close_without_consuming_the_next_token() {
        let src = b"number[ ;";
        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(src, &mut s, request(3), POSTFIX),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
        let mut s = Parser::empty(Mode::Tsx);
        let mut q = request(3);
        q.context.type_probe = true;
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, POSTFIX) else {
            panic!("expected recovered array")
        };
        assert_eq!((n.span.stop, s.log.checkpoint()), (7, 2));
        assert!(matches!(s.node(n.id).unwrap().kind, Kind::ArrayType(_)));
        assert!(matches!(
            probe_incremental(b"number[0x", &mut s, q, POSTFIX),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
    }

    fn index(src: &[u8], s: &mut Parser) -> (Request, Frame) {
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, s, request(1), name).is_ok());
        let mut q = request(3);
        q.pos = 1;
        let Step::Call(child, inner, frame) = enter(src, s, q, POSTFIX) else {
            panic!("expected primary call")
        };
        let reply = probe_incremental(src, s, inner, child);
        let Step::Call(Rule::Node(NodeRule::Type), operand, frame) = resume(src, s, frame, reply)
        else {
            panic!("expected index type")
        };
        assert_eq!((operand.depth, operand.pos, s.log.checkpoint()), (2, 11, 5));
        assert!(!operand.context.allow_conditional_type && operand.context.await_context);
        (operand, frame)
    }

    #[test]
    fn index_cut_and_pending_use_the_open_bracket_and_outer_checkpoint() {
        let src = b"p number[][ string]!";
        let mut s = Parser::empty(Mode::Ts);
        let (_, frame) = index(src, &mut s);
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert!(matches!(
            resume(src, &mut s, frame, miss),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 11
            })))
        ));
        let mut s = Parser::empty(Mode::Tsx);
        let (_, frame) = index(src, &mut s);
        let pending = Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery)));
        assert!(matches!(
            resume(src, &mut s, frame, pending),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::TypeQuery))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        let mut s = Parser::empty(Mode::Tsx);
        let (q, frame) = index(src, &mut s);
        let answer = probe_incremental(src, &mut s, q, Rule::Node(NodeRule::KeywordType));
        let Step::Done(Ok(Value::Node(n))) = resume(src, &mut s, frame, answer) else {
            panic!("expected completed index")
        };
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let Kind::JsDocNonNullableType(access, true) = s.node(n.id).unwrap().kind else {
            panic!("expected non-nullable")
        };
        let Kind::IndexedAccessType(array, key) = s.node(access).unwrap().kind else {
            panic!("expected indexed access")
        };
        assert!(matches!(s.node(array).unwrap().kind, Kind::ArrayType(_)));
        assert!(matches!(
            s.node(key).unwrap().kind,
            Kind::KeywordType(TokenKind::KwString)
        ));
        assert_eq!(s.log.checkpoint(), 8);
    }
}
