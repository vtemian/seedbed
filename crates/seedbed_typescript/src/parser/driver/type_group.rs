use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish, type_close};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};
use alloc::boxed::Box;

pub(super) struct Head {
    saved: usize,
    context: Context,
    left: Span,
}

fn group(state: &mut Parser, inner: Request, left: Token) -> Step {
    let head = Head {
        saved: state.log.checkpoint(),
        context: inner.context,
        left: left.span,
    };
    let child = Request {
        pos: left.span.stop,
        ..inner
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::Types(Box::new(TypeFrame::Group(head))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind == TokenKind::LeftParen {
        group(state, inner, left)
    } else {
        failed(ParseError::Miss)
    }
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: &Head, child: cursor::Read) -> Step {
    let stop = match type_close::read(
        src,
        state,
        child.stop,
        TokenKind::RightParen,
        head.context.type_probe,
    ) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.left.start,
                stop,
            },
            context: head.context,
            kind: Kind::ParenthesizedType(child.node.id),
        },
    )
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(child) => close(src, state, head, child),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.left.stop,
        }),
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Goal, Mode, NodeRule, ParseError, Rule, TokenKind};

    const GROUP: Rule = Rule::Node(NodeRule::ParenthesizedType);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                allow_conditional_type: false,
                ..Context::root()
            },
        }
    }

    fn via_keyword(src: &[u8], state: &mut Parser, probe: bool) -> Step {
        let q = request(2, probe);
        let Step::Call(Rule::Node(NodeRule::Type), child, frame) = enter(src, state, q, GROUP)
        else {
            panic!("expected a nested type")
        };
        assert_eq!(child.depth, 1);
        assert_eq!(child.pos, state.log.token(0).unwrap().span.stop);
        assert!(!child.context.allow_conditional_type);
        assert_eq!(child.context.type_probe, probe);
        let ty = probe_incremental(src, state, child, Rule::Node(NodeRule::KeywordType));
        resume(src, state, frame, ty)
    }

    fn check_group_tokens(mode: Mode) {
        for (text, probe, stop, count) in [
            (" (number )", false, 10, 3),
            (" (number )", true, 10, 3),
            (" (number ,", true, 8, 2),
            (" (number", true, 8, 2),
        ] {
            let mut s = Parser::empty(mode);
            let Step::Done(Ok(Value::Node(n))) = via_keyword(text.as_bytes(), &mut s, probe) else {
                panic!("expected a grouped type")
            };
            assert_eq!((n.span.start, n.span.stop), (1, stop));
            let node = s.node(n.id).unwrap();
            assert_eq!(node.context.type_probe, probe);
            let Kind::ParenthesizedType(child) = node.kind else {
                panic!("expected a grouped type node")
            };
            assert!(matches!(
                s.node(child).unwrap().kind,
                Kind::KeywordType(TokenKind::KwNumber)
            ));
            assert_eq!(s.log.checkpoint(), count);
            if count == 3 {
                let close = s.log.token(2).unwrap();
                assert!(matches!(close.goal, Goal::Normal));
                assert!(close.kind == TokenKind::RightParen);
            }
        }
    }

    #[test]
    fn group_records_only_real_parentheses() {
        check_group_tokens(Mode::Ts);
        check_group_tokens(Mode::Tsx);
    }

    #[test]
    fn group_cuts_the_inner_type_and_blames_an_actual_mismatched_closer() {
        for (src, offset) in [("( ;", 1), ("(number  ]", 9), ("(number  ", 9)] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                via_keyword(src.as_bytes(), &mut s, false),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset: at })))
                    if at == offset
            ));
        }
        for probe in [false, true] {
            let mut s = Parser::empty(Mode::Tsx);
            assert!(matches!(
                via_keyword(b"(void /*", &mut s, probe),
                Step::Done(Err(StageError::Parse(ParseError::Lexical(_))))
            ));
        }
    }

    #[test]
    fn a_pending_type_restores_the_live_prefix() {
        let src = b"p ({[K in T]: U; get x(){class C{}}})";
        let mut s = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        let Ok(Value::Node(p)) = probe_incremental(src, &mut s, request(1, false), name) else {
            panic!("expected a prefix")
        };
        let mut q = request(64, false);
        q.pos = p.span.stop;
        assert!(matches!(
            suspend_declaration(src, &mut s, q, GROUP),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        q.depth = 1;
        assert!(matches!(
            probe_incremental(src, &mut s, q, GROUP),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
