use super::parameter::Front;
use super::{Frame, ParameterFrame, Reply, Step, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Prefix {
    front: Front,
    q: Request,
    dots: Option<Parsed>,
}

pub(super) struct Head {
    front: Front,
    q: Request,
    dots: Option<Parsed>,
    name: Parsed,
    question: Option<Parsed>,
}

pub(super) fn start(q: Request, front: Front) -> Step {
    Step::Call(
        Rule::Node(NodeRule::RestParameter),
        q,
        Frame::Parameters(Box::new(ParameterFrame::ParameterRest(q, front))),
    )
}

fn lead(probe: bool, kind: TokenKind) -> bool {
    probe
        || NameRole::Ordinary.accepts(kind)
        || matches!(
            kind,
            TokenKind::LeftBracket | TokenKind::LeftBrace | TokenKind::Eof
        )
}

fn binding_name(head: Prefix) -> Step {
    Step::Call(
        Rule::Node(NodeRule::BindingName),
        head.q,
        Frame::Parameters(Box::new(ParameterFrame::ParameterName(head))),
    )
}

pub(super) fn after_rest(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    front: Front,
    reply: Reply,
) -> Step {
    let rest = match reply {
        Ok(Value::Node(rest)) => rest,
        Err(StageError::Parse(ParseError::Miss)) => {
            return binding_name(Prefix {
                front,
                q,
                dots: None,
            });
        }
        Err(StageError::Pending(target)) => return pending(state, front.saved, target),
        other => return Step::Done(other),
    };
    let pos = rest.span.stop;
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !lead(q.context.type_probe, item.kind) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    binding_name(Prefix {
        front,
        q: Request { pos, ..q },
        dots: Some(rest),
    })
}

pub(super) fn after_name(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Prefix,
    reply: Reply,
) -> Step {
    if !head.q.context.type_probe {
        return after_private(src, state, head, reply);
    }
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => Step::Call(
            Rule::Node(NodeRule::PrivateName),
            head.q,
            Frame::Parameters(Box::new(ParameterFrame::ParameterPrivate(head))),
        ),
        other => after_private(src, state, head, other),
    }
}

fn annotation(head: Head) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Annotation),
        head.q,
        Frame::Parameters(Box::new(ParameterFrame::ParameterAnnotation(head))),
    )
}

fn question(src: Input<'_, '_>, state: &mut Parser, base: Prefix, name: Parsed) -> Step {
    let item = match scan(src, name.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let mut head = Head {
        front: base.front,
        q: Request {
            pos: name.span.stop,
            ..base.q
        },
        dots: base.dots,
        name,
        question: None,
    };
    if item.kind != TokenKind::Question {
        return annotation(head);
    }
    let marker = match record(state, head.q.context, item, Kind::QuestionToken) {
        Ok(value) => value,
        Err(e) => return failed(e),
    };
    head.q.pos = marker.span.stop;
    head.question = Some(marker);
    annotation(head)
}

fn missing(src: Input<'_, '_>, state: &mut Parser, head: Prefix) -> Step {
    if head.dots.is_none() {
        state.log.rewind(head.front.saved);
        return failed(ParseError::Miss);
    }
    let pos = head.q.pos;
    if !head.q.context.type_probe {
        return failed(ParseError::SyntaxError { offset: pos });
    }
    let node = Node {
        context: head.q.context,
        span: Span {
            start: pos,
            stop: pos,
        },
        kind: Kind::Identifier,
    };
    match state.push(node) {
        Ok(name) => question(src, state, head, name),
        Err(e) => failed(e),
    }
}

pub(super) fn after_private(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Prefix,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(name)) => question(src, state, head, name),
        Err(StageError::Parse(ParseError::Miss)) => missing(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.front.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_annotation(state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    let ty = match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(ty) => {
                head.q.pos = ty.stop;
                Some(ty.node)
            }
            None => return Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => None,
        Err(StageError::Pending(target)) => return pending(state, head.front.saved, target),
        other => return Step::Done(other),
    };
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        head.q,
        Frame::Parameters(Box::new(ParameterFrame::ParameterDefault(head, ty))),
    )
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn child(value: Option<Parsed>) -> Option<NodeId> {
    let Some(item) = value else {
        return None;
    };
    Some(item.id)
}

fn wrap(
    state: &mut Parser,
    head: Head,
    ty: Option<Parsed>,
    init: Option<Parsed>,
    stop: usize,
) -> Step {
    let start = match head.front.mods {
        Some(_) => head.front.first,
        None => match head.dots {
            Some(dots) => dots.span.start,
            None => head.name.span.start,
        },
    };
    let node = Node {
        span: Span { start, stop },
        context: head.q.context,
        kind: Kind::Parameter {
            modifiers: head.front.mods,
            dots: child(head.dots),
            name: head.name.id,
            question: child(head.question),
            ty: child(ty),
            init: child(init),
        },
    };
    publish(state, node)
}

pub(super) fn finish(state: &mut Parser, head: Head, ty: Option<Parsed>, reply: Reply) -> Step {
    match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(init) => wrap(state, head, ty, Some(init.node), init.stop),
            None => Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let stop = head.q.pos;
            wrap(state, head, ty, None, stop)
        }
        Err(StageError::Pending(target)) => pending(state, head.front.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule};

    const PARAMETER: Rule = Rule::Node(NodeRule::Parameter);

    fn request(probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn rest_pattern_question_and_default_have_separate_children() {
        let src = b" ... [x] ? = value ,";
        let mut state = Parser::empty(Mode::Ts);
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(false), PARAMETER)
        else {
            panic!("expected a binding parameter")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 18));
        let Kind::Parameter {
            modifiers: None,
            dots: Some(dots),
            name,
            question: Some(marker),
            ty: None,
            init: Some(init),
        } = state.node(p.id).unwrap().kind
        else {
            panic!("expected the rest, question and initializer")
        };
        assert!(matches!(
            state.node(dots).unwrap().kind,
            Kind::DotDotDotToken
        ));
        assert!(matches!(
            state.node(name).unwrap().kind,
            Kind::ArrayBindingPattern(_)
        ));
        assert!(matches!(
            state.node(marker).unwrap().kind,
            Kind::QuestionToken
        ));
        let value = state.node(init).unwrap();
        assert_eq!((value.span.start, value.span.stop), (13, 18));
        assert_eq!(state.log.checkpoint(), 7);
    }

    #[test]
    fn a_probe_can_insert_all_three_missing_children_without_recording_tokens() {
        let mut state = Parser::empty(Mode::Tsx);
        let src = b" ... ? : = )";
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(true), PARAMETER)
        else {
            panic!("expected a recovered parameter")
        };
        assert_eq!((p.span.start, p.span.stop), (1, 10));
        let Kind::Parameter {
            dots: Some(_),
            name,
            question: Some(_),
            ty: Some(ty),
            init: Some(init),
            ..
        } = state.node(p.id).unwrap().kind
        else {
            panic!("expected missing name, annotation and default")
        };
        for (id, offset) in [(name, 4), (ty, 8), (init, 10)] {
            let item = state.node(id).unwrap();
            assert_eq!((item.span.start, item.span.stop), (offset, offset));
            assert!(item.context.type_probe);
        }
        assert!(matches!(state.node(name).unwrap().kind, Kind::Identifier));
        assert!(matches!(
            state.node(ty).unwrap().kind,
            Kind::MissingTypeReference
        ));
        assert!(matches!(state.node(init).unwrap().kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn private_names_require_a_probe_and_do_not_need_rest() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" #x";
        assert!(matches!(
            probe_incremental(src, &mut state, request(false), PARAMETER),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(true), PARAMETER)
        else {
            panic!("expected a private name")
        };
        let Kind::Parameter {
            name, dots: None, ..
        } = state.node(p.id).unwrap().kind
        else {
            panic!("expected a plain parameter")
        };
        assert!(matches!(
            state.node(name).unwrap().kind,
            Kind::PrivateIdentifier
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn rest_validates_the_next_token_before_trying_a_required_name() {
        for (src, offset) in [(" ...  )", 6), (" ...  #x", 6), (" ...  ", 4)] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(false), PARAMETER),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
            assert_eq!(state.log.checkpoint(), 1);
        }
        for src in [".../*", "...x/*", "...x?/*"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(false), PARAMETER),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset }
                ))) if offset == src.len()
            ));
        }
    }

    #[test]
    fn pending_or_missing_binding_rewinds_every_group_and_preserves_earlier_tokens() {
        for (text, target) in [
            (
                "p @a ...x?: {[K in T]: U; get x(){class C{}}}",
                Some(NodeRule::ExportedDeclaration),
            ),
            (
                "p @a ...x? = y=>{class C{}}",
                Some(NodeRule::ExportedDeclaration),
            ),
            ("p @a )", None),
        ] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(false), name).is_ok());
            let mut q = request(target.is_none());
            q.pos = 1;
            let result = if target.is_some() {
                suspend_declaration(src, &mut state, q, PARAMETER)
            } else {
                probe_incremental(src, &mut state, q, PARAMETER)
            };
            match (target, result) {
                (
                    Some(NodeRule::ExportedDeclaration),
                    Err(StageError::Pending(Rule::Node(NodeRule::ExportedDeclaration))),
                )
                | (None, Err(StageError::Parse(ParseError::Miss))) => {}
                _ => panic!("unexpected parameter result"),
            }
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
    }
}
