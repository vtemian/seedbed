use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{self, Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) struct Head {
    q: Request,
    saved: usize,
}

pub(super) fn start(state: &Parser, q: Request) -> Step {
    let head = Head {
        saved: state.log.checkpoint(),
        q: Request {
            context: Context {
                in_jsdoc: true,
                ..q.context
            },
            ..q
        },
    };
    Step::Doc(
        Rule::Node(NodeRule::JsdocNamepathType),
        head.q,
        Frame::Types(Box::new(TypeFrame::DocPath(head))),
        head.q.pos,
    )
}

fn leave(src: Input<'_, '_>, state: &mut Parser, saved: usize, reply: Reply) -> Step {
    match reply {
        Ok(value) => match reader::finish(src, state.mode, &mut state.log, saved) {
            Ok(()) => Step::Done(Ok(value)),
            Err(e) => failed(e),
        },
        Err(e) => Step::Done(Err(e)),
    }
}

fn typed(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let next = src.with_entry(head.q.pos);
    let first = match scan(next, head.q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if first.kind == TokenKind::KwModule {
        return failed(ParseError::Miss);
    }
    let dots = if first.kind == TokenKind::Ellipsis {
        let span = first.span;
        if let Err(e) = state.log.push(first) {
            return failed(e);
        }
        Some(span)
    } else {
        None
    };
    let pos = match dots {
        Some(span) => span.stop,
        None => head.q.pos,
    };
    Step::Doc(
        Rule::Node(NodeRule::TypeOrPredicate),
        Request { pos, ..head.q },
        Frame::Types(Box::new(TypeFrame::DocTyped(head, dots))),
        head.q.pos,
    )
}

pub(super) fn after_path(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => typed(src, state, head),
        other => leave(src, state, head.saved, other),
    }
}

fn variadic(
    state: &mut Parser,
    head: Head,
    item: cursor::Read,
    dots: Option<Span>,
) -> Result<cursor::Read, ParseError> {
    let Some(span) = dots else {
        return Ok(item);
    };
    let node = state.push(Node {
        span: Span {
            start: span.start,
            stop: item.node.span.stop,
        },
        context: head.q.context,
        kind: Kind::JsDocVariadicType(item.node.id),
    })?;
    Ok(cursor::Read {
        node,
        stop: item.stop,
    })
}

fn optional(src: Input<'_, '_>, state: &mut Parser, head: Head, item: cursor::Read) -> Step {
    let reader = src.with_entry(head.q.pos);
    let equal = match scan(reader, item.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if equal.kind != TokenKind::Equal {
        return cursor::done(item);
    }
    let stop = equal.span.stop;
    if let Err(e) = state.log.push(equal) {
        return failed(e);
    }
    super::publish(
        state,
        Node {
            span: Span {
                start: item.node.span.start,
                stop,
            },
            context: head.q.context,
            kind: Kind::JsDocOptionalType(item.node.id),
        },
    )
}

fn operand(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    dots: Option<Span>,
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            match variadic(state, head, item, dots) {
                Ok(ty) => optional(src, state, head, ty),
                Err(e) => failed(e),
            }
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => match dots {
            Some(span) => failed(ParseError::SyntaxError { offset: span.stop }),
            None => failed(ParseError::Miss),
        },
        other => Step::Done(other),
    }
}

pub(super) fn after_operand(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    dots: Option<Span>,
    reply: Reply,
) -> Step {
    match operand(src, state, head, dots, reply) {
        Step::Done(value) => leave(src, state, head.saved, value),
        other @ (Step::Call(..) | Step::Doc(..)) => other,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const TYPED: Rule = Rule::Node(NodeRule::JsdocParameterType);
    const LIST: Rule = Rule::Delimited(DelimitedRule::JsdocParameters);

    fn q(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn variadic_optional_restores_the_parent_and_commits_each_prefix_once() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let text = b"...\n* T\n* =";
            let Ok(Value::Node(n)) = probe_incremental(text, &mut s, q(64), TYPED) else {
                panic!("expected an optional parameter type")
            };
            assert_eq!(n.span.stop, text.len());
            let Kind::JsDocOptionalType(id) = s.node(n.id).unwrap().kind else {
                panic!("expected the outer optional wrapper")
            };
            let rest = s.node(id).unwrap();
            assert!(matches!(rest.kind, Kind::JsDocVariadicType(_)));
            assert_eq!((rest.span.start, rest.span.stop), (0, 7));
            assert_eq!(s.log.checkpoint(), 5);
            for i in [1, 3] {
                let t = s.log.token(i).unwrap();
                assert!(t.kind == TokenKind::Star && matches!(t.goal, Goal::Normal));
                assert!(t.preceding_line_break());
                assert!(!s.log.token(i + 1).unwrap().preceding_line_break());
            }
        }
    }

    #[test]
    fn pending_after_dots_rewinds_to_the_saved_prefix() {
        let mut s = Parser::empty(Mode::Ts);
        let text = b"p ...T";
        let name = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(text, &mut s, q(1), name).is_ok());
        let request = Request { pos: 1, ..q(8) };
        let Step::Doc(_, _, path, 1) = enter(text, &mut s, request, TYPED) else {
            panic!("expected the namepath attempt")
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        let Step::Doc(_, child, continuation, 1) = resume(text, &mut s, path, miss) else {
            panic!("expected the variadic operand")
        };
        assert_eq!((child.pos, child.depth), (5, 7));
        assert_eq!(s.log.checkpoint(), 2);
        let target = Rule::Node(NodeRule::Type);
        assert!(matches!(
            resume(text, &mut s, continuation, Err(StageError::Pending(target))),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::Type))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert!(s.log.token(1).is_none());
    }

    #[test]
    fn namepath_has_priority_and_keeps_its_own_goal() {
        let mut s = Parser::empty(Mode::Ts);
        let text = " /*π*/ module:pkg.T,U".as_bytes();
        assert!(matches!(
            probe_incremental(text, &mut s, q(1), TYPED),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let Ok(Value::Node(n)) = probe_incremental(text, &mut s, q(2), TYPED) else {
            panic!("expected the module namepath")
        };
        assert_eq!((n.span.start, n.span.stop), (8, 20));
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::JsDocNamepathType
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert!(matches!(s.log.token(0).unwrap().goal, Goal::JsdocNamepath));
    }

    #[test]
    fn list_end_tracks_last_node_and_nested_scans_keep_the_outer_entry() {
        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Delimited(span, xs)) =
            probe_incremental(b"(T\n* , U\n* )", &mut s, q(64), LIST)
        else {
            panic!("expected separated parameter spans")
        };
        assert_eq!((span.stop, xs.span.start, xs.span.stop), (12, 1, 8));
        assert_eq!(xs.values.len(), 2);
        assert!(!xs.trailing_comma);
        assert_eq!(s.log.checkpoint(), 7);
        let nested = b"(function(\n* T=\n* , U))";
        assert!(matches!(
            probe_incremental(nested, &mut s, q(64), LIST),
            Ok(Value::Delimited(outer, _)) if outer.stop == nested.len()
        ));
    }

    #[test]
    fn optional_prefetch_and_lexical_errors_use_the_reference_offsets() {
        for (text, offset) in [
            ("(T=\n* , U)", 4),
            ("(T\n* * , U)", 5),
            ("(\n* number)", 4),
            ("(function(T\n* * , U))", 14),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, q(64), LIST),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"...\n* /*", &mut s, q(64), TYPED),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 8 }
            )))
        ));
    }
}
