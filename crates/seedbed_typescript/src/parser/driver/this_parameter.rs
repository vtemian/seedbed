use super::{Frame, ParameterFrame, Reply, Step, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Head {
    saved: usize,
    context: Context,
    name: Span,
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let kw = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwThis {
        return failed(ParseError::Miss);
    }
    let head = Head {
        saved: state.log.checkpoint(),
        context: inner.context,
        name: kw.span,
    };
    let child = Request {
        pos: kw.span.stop,
        ..inner
    };
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Annotation),
        child,
        Frame::Parameters(Box::new(ParameterFrame::ThisType(head))),
    )
}

pub(super) fn finish(state: &mut Parser, head: &Head, reply: Reply) -> Step {
    let (ty, stop) = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(ty) => (Some(ty.node.id), ty.stop),
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => (None, head.name.stop),
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.name.start,
                stop,
            },
            context: head.context,
            kind: Kind::ThisParameter {
                name_stop: head.name.stop,
                ty,
            },
        },
    )
}

#[cfg(test)]
mod tests {
    use alloc::format;

    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};

    const THIS: Rule = Rule::Node(NodeRule::ThisParameter);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn a_bare_this_keeps_its_spelling_and_leaves_the_separator() {
        for name in ["this", r"th\u0069s"] {
            let text = format!(" /*a*/ {name} ,");
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) =
                probe_incremental(text.as_bytes(), &mut state, request(2, false), THIS)
            else {
                panic!("expected an untyped this parameter")
            };
            let stop = 7 + name.len();
            assert_eq!((p.span.start, p.span.stop), (7, stop));
            let node = state.node(p.id).unwrap();
            assert!(
                matches!(node.kind, Kind::ThisParameter { name_stop, ty: None } if name_stop == stop)
            );
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::KwThis
            ));
        }
    }

    #[test]
    fn the_annotation_extends_the_parameter_but_preserves_the_name() {
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Node(p)) =
            probe_incremental(b" this : /*x*/ )", &mut state, request(2, true), THIS)
        else {
            panic!("expected a missing type in a probe")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 7));
        let Kind::ThisParameter {
            name_stop: 5,
            ty: Some(id),
        } = state.node(p.id).unwrap().kind
        else {
            panic!("missing annotation")
        };
        let ty = state.node(id).unwrap();
        assert_eq!((ty.span.start, ty.span.stop), (7, 7));
        assert!(matches!(ty.kind, Kind::MissingTypeReference));
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn an_unavailable_type_restores_both_prefixes() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"x this : {[K in T]: U; get x(){class C{}}}";
        let mut q = request(64, false);
        let name = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(src, &mut state, q, name).is_ok());
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut state, q, THIS),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn only_a_miss_can_omit_the_type() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"that", &mut state, request(1, false), THIS),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"this", &mut state, request(1, false), THIS),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"this /*", &mut state, request(2, false), THIS),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 7 }
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }
}
