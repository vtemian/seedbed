use super::import_token::{self, Mode};
use super::{Frame, JsxFrame, Reply, Step, cursor, failed, missing_expression, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, JsxEntry, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::jsx_delimiter::entry_goal;
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Form {
    Container,
    Attribute,
    Child,
}

#[derive(Clone, Copy)]
pub(super) enum Tag {
    None,
    Attribute,
    Child(NodeId),
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    saved: usize,
    start: usize,
    q: Request,
    marker: Tag,
}

fn accepts(src: Input<'_, '_>, state: &Parser, pos: usize, form: Form, goal: Goal) -> bool {
    if matches!(form, Form::Attribute) || !matches!(goal, Goal::JsxChild) {
        return true;
    }
    let spread = matches!(
        scan(src, pos, Goal::Normal, state.mode),
        Ok(t) if t.kind == TokenKind::Ellipsis
    );
    spread == matches!(form, Form::Child)
}

fn left(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    form: Form,
) -> Result<Span, ParseError> {
    let goal = match form {
        Form::Container => entry_goal(q.context.jsx_entry),
        Form::Attribute => Goal::Normal,
        Form::Child => Goal::JsxChild,
    };
    let token = match scan(src, q.pos, goal, state.mode) {
        Ok(t) if t.kind == TokenKind::LeftBrace => t,
        Ok(_) => return Err(ParseError::Miss),
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    let span = token.span;
    if !accepts(src, state, span.stop, form, goal) {
        return Err(ParseError::Miss);
    }
    state.log.push(token)?;
    Ok(span)
}

fn child_marker(item: Parsed) -> (Tag, usize) {
    (Tag::Child(item.id), item.span.stop)
}

fn marker(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    form: Form,
) -> Result<(Tag, usize), ParseError> {
    match form {
        Form::Container => Ok((Tag::None, q.pos)),
        Form::Attribute => {
            let span = import_token::take(src, state, q.pos, TokenKind::Ellipsis, Mode::Required)?;
            Ok((Tag::Attribute, span.stop))
        }
        Form::Child => {
            let t = match scan(src, q.pos, Goal::Normal, state.mode) {
                Ok(t) if t.kind == TokenKind::Ellipsis => t,
                Ok(_) => return Err(ParseError::SyntaxError { offset: q.pos }),
                Err(e) => return Err(ParseError::Lexical(e)),
            };
            let item = record(state, q.context, t, Kind::DotDotDotToken)?;
            Ok(child_marker(item))
        }
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request, form: Form) -> Step {
    let saved = state.log.checkpoint();
    let span = match left(src, state, inner, form) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let q = Request {
        pos: span.stop,
        ..inner
    };
    let (marker, pos) = match marker(src, state, q, form) {
        Ok(v) => v,
        Err(e) => return failed(e),
    };
    let head = Head {
        start: span.start,
        saved,
        q: Request { pos, ..q },
        marker,
    };
    let context = Context {
        jsx_entry: JsxEntry::Expression,
        ..inner.context
    };
    Step::Call(
        Rule::Node(NodeRule::Expression),
        Request {
            pos,
            context,
            ..inner
        },
        Frame::Jsx(Box::new(JsxFrame::Container(head))),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head, pos: usize, kind: Kind) -> Step {
    let span = match import_token::take(src, state, pos, TokenKind::RightBrace, Mode::Required) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.start,
                stop: span.stop,
            },
            context: head.q.context,
            kind,
        },
    )
}

pub(super) fn finish(src: Input<'_, '_>, s: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => {
                let value = item.node.id;
                let kind = match head.marker {
                    Tag::None => Kind::JsxExpression(None, Some(value)),
                    Tag::Child(id) => Kind::JsxExpression(Some(id), Some(value)),
                    Tag::Attribute => Kind::JsxSpreadAttribute(value),
                };
                close(src, s, head, item.stop, kind)
            }
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = head.q.pos;
            match head.marker {
                Tag::None => close(src, s, head, pos, Kind::JsxExpression(None, None)),
                Tag::Attribute | Tag::Child(_) => missing_expression(src, s, pos),
            }
        }
        Err(StageError::Pending(target)) => pending(s, head.saved, target),
        Err(e) => Step::Done(Err(e)),
    }
}
