use super::tuple::{self, Head, Shape};
use super::{Frame, Step, failed};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, NodeId, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, Token, TokenKind};

struct Label {
    dots: Option<Token>,
    name: Token,
    question: Option<Token>,
    colon: Token,
}

fn colon(
    src: Input<'_, '_>,
    mode: Mode,
    dots: Option<Token>,
    name: Token,
    question: Token,
) -> Result<Label, ParseError> {
    let colon = match scan(src, question.span.stop, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if colon.kind != TokenKind::Colon {
        return Err(ParseError::Miss);
    }
    Ok(Label {
        dots,
        name,
        question: Some(question),
        colon,
    })
}

fn question(
    src: Input<'_, '_>,
    mode: Mode,
    dots: Option<Token>,
    name: Token,
) -> Result<Label, ParseError> {
    let t = match scan(src, name.span.stop, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if t.kind == TokenKind::Question {
        return colon(src, mode, dots, name, t);
    }
    if t.kind != TokenKind::Colon {
        return Err(ParseError::Miss);
    }
    Ok(Label {
        dots,
        name,
        question: None,
        colon: t,
    })
}

fn label_at(
    src: Input<'_, '_>,
    mode: Mode,
    dots: Option<Token>,
    name: Token,
) -> Result<Label, ParseError> {
    if NameRole::Property.accepts(name.kind) {
        question(src, mode, dots, name)
    } else {
        Err(ParseError::Miss)
    }
}

fn read(src: Input<'_, '_>, mode: Mode, pos: usize, active: bool) -> Result<Label, ParseError> {
    let first = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !active {
        return Err(ParseError::Exhausted);
    }
    if first.kind == TokenKind::Ellipsis {
        let name = match scan(src, first.span.stop, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return Err(ParseError::Lexical(e)),
        };
        label_at(src, mode, Some(first), name)
    } else {
        label_at(src, mode, None, first)
    }
}

fn marker(
    state: &mut Parser,
    context: Context,
    token: Option<Token>,
    kind: Kind,
) -> Result<Option<NodeId>, ParseError> {
    let Some(t) = token else {
        return Ok(None);
    };
    let value = record(state, context, t, kind)?;
    Ok(Some(value.id))
}

fn first_pos(label: &Label) -> usize {
    match &label.dots {
        Some(dots) => dots.span.start,
        None => label.name.span.start,
    }
}

fn prefix(state: &mut Parser, q: Request, label: Label) -> Result<Head, ParseError> {
    let saved = state.log.checkpoint();
    let start = first_pos(&label);
    let inner = Request {
        pos: label.colon.span.stop,
        ..q
    };
    let dots = marker(state, q.context, label.dots, Kind::DotDotDotToken)?;
    let name = record(state, q.context, label.name, Kind::Identifier)?;
    let question = marker(state, q.context, label.question, Kind::QuestionToken)?;
    state.log.push(label.colon)?;
    Ok(Head {
        saved,
        inner,
        start,
        shape: Shape::Named(dots, name.id, question),
    })
}

pub(super) fn named(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let label = match read(src, state.mode, q.pos, q.depth != 0) {
        Ok(label) => label,
        Err(e) => return failed(e),
    };
    match prefix(state, q, label) {
        Ok(head) => tuple::operand(src, state, head),
        Err(e) => failed(e),
    }
}

pub(super) fn element(src: Input<'_, '_>, state: &Parser, q: Request) -> Step {
    match read(src, state.mode, q.pos, true) {
        Ok(_) => Step::Call(
            Rule::Node(NodeRule::NamedTupleMember),
            q,
            Frame::Cut(state.log.checkpoint(), q.pos),
        ),
        Err(_) => Step::Call(Rule::Node(NodeRule::TupleElementType), q, Frame::Forward),
    }
}
