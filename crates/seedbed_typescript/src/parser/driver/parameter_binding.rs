use super::parameter::Front;
use super::{Frame, Reply, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::primary::record;
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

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
        Frame::ParameterRest(q, front),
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
        Frame::ParameterName(head),
    )
}

pub(super) fn after_rest(
    src: &[u8],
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

pub(super) fn after_name(src: &[u8], state: &mut Parser, head: Prefix, reply: Reply) -> Step {
    if !head.q.context.type_probe {
        return after_private(src, state, head, reply);
    }
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => Step::Call(
            Rule::Node(NodeRule::PrivateName),
            head.q,
            Frame::ParameterPrivate(head),
        ),
        other => after_private(src, state, head, other),
    }
}

fn annotation(head: Head) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Annotation),
        head.q,
        Frame::ParameterAnnotation(head),
    )
}

fn question(src: &[u8], state: &mut Parser, base: Prefix, name: Parsed) -> Step {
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

fn missing(src: &[u8], state: &mut Parser, head: Prefix) -> Step {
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

pub(super) fn after_private(src: &[u8], state: &mut Parser, head: Prefix, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(name)) => question(src, state, head, name),
        Err(StageError::Parse(ParseError::Miss)) => missing(src, state, head),
        Err(StageError::Pending(target)) => pending(state, head.front.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_annotation(state: &mut Parser, mut head: Head, reply: Reply) -> Step {
    let ty = match reply {
        Ok(Value::Node(ty)) => {
            head.q.pos = ty.span.stop;
            Some(ty)
        }
        Err(StageError::Parse(ParseError::Miss)) => None,
        Err(StageError::Pending(target)) => return pending(state, head.front.saved, target),
        other => return Step::Done(other),
    };
    Step::Call(
        Rule::Node(NodeRule::Initializer),
        head.q,
        Frame::ParameterDefault(head, ty),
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
        Ok(Value::Node(init)) => wrap(state, head, ty, Some(init), init.span.stop),
        Err(StageError::Parse(ParseError::Miss)) => {
            let stop = head.q.pos;
            wrap(state, head, ty, None, stop)
        }
        Err(StageError::Pending(target)) => pending(state, head.front.saved, target),
        other => Step::Done(other),
    }
}
