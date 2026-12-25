use super::function_signature::{self, Key, Owner};
use super::{
    Frame, Reply, SignatureFrame, Step, accessor_signature, failed, groups_static, object_marks,
    parameter, paren_arrow, pending, signature,
};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

enum Form {
    Accessor(bool),
    Method(bool, Option<Span>),
}

pub(super) struct Lead {
    q: Request,
    saved: usize,
    start: usize,
    mods: Option<Items>,
    form: Form,
}

fn name_call(lead: Lead) -> Step {
    Step::Call(
        Rule::Node(NodeRule::PropertyName),
        lead.q,
        Frame::Signatures(Box::new(SignatureFrame::ObjectName(lead))),
    )
}

fn keyword(getter: bool) -> TokenKind {
    if getter {
        TokenKind::KwGet
    } else {
        TokenKind::KwSet
    }
}

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn accessor_start(state: &Parser, mods: &Option<Items>, pos: usize) -> usize {
    match mods {
        Some(items) => parameter::start_byte(state, items),
        None => pos,
    }
}

pub(super) fn accessor(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    head: (usize, bool),
    mods: Option<Items>,
) -> Step {
    let (saved, getter) = head;
    let Ok(kw) = scan(src, q.pos, Goal::Normal, state.mode) else {
        return paren_arrow::rollback(state, saved);
    };
    if kw.kind != keyword(getter) {
        return paren_arrow::rollback(state, saved);
    }
    let Ok(next) = scan(src, kw.span.stop, Goal::Normal, state.mode) else {
        return paren_arrow::rollback(state, saved);
    };
    if !accessor_signature::name_ahead(next.kind) {
        return paren_arrow::rollback(state, saved);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let start = accessor_start(state, &mods, kw.span.start);
    let pos = kw.span.stop;
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    name_call(Lead {
        q: Request { pos, ..q },
        saved,
        start,
        mods,
        form: Form::Accessor(getter),
    })
}

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn is_async(state: &Parser, q: Request, mods: &Option<Items>) -> bool {
    if let Some(flags) = q.context.class_member {
        return flags.is_async;
    }
    match mods {
        Some(items) => groups_static::search(state, items, true),
        None => false,
    }
}

pub(super) fn method(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    head: (usize, usize),
    mods: Option<Items>,
) -> Step {
    let (saved, start) = head;
    let asynchronous = is_async(state, q, &mods);
    let (pos, symbol) = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(x) => {
            if x.kind == TokenKind::Star {
                let span = x.span;
                if let Err(e) = state.log.push(x) {
                    return failed(e);
                }
                (span.stop, Some(span))
            } else {
                (q.pos, None)
            }
        }
        Err(_) => (q.pos, None),
    };
    name_call(Lead {
        q: Request { pos, ..q },
        saved,
        start,
        mods,
        form: Form::Method(asynchronous, symbol),
    })
}

fn after_name(src: Input<'_, '_>, state: &mut Parser, lead: Lead, key: Parsed) -> Step {
    let q = lead.q;
    match lead.form {
        Form::Accessor(getter) => function_signature::types(Key {
            q: Request {
                pos: key.span.stop,
                ..q
            },
            saved: lead.saved,
            start: lead.start,
            anchor: q.pos,
            is_async: false,
            generator: false,
            owner: Owner::Accessor(getter, lead.mods, key.id),
        }),
        Form::Method(asynchronous, star) => {
            let enabled = q.context.class_member.is_none();
            let marks = match object_marks::read(src, state, key.span.stop, enabled) {
                Ok(marks) => marks,
                Err(e) => return failed(e),
            };
            if star.is_none() {
                let t = match scan(src, marks.pos, Goal::Normal, state.mode) {
                    Ok(t) => t,
                    Err(e) => return failed(ParseError::Lexical(e)),
                };
                if !signature::ahead(t.kind) {
                    return paren_arrow::rollback(state, lead.saved);
                }
            }
            function_signature::types(Key {
                q: Request {
                    pos: marks.pos,
                    ..q
                },
                saved: lead.saved,
                start: lead.start,
                anchor: marks.pos,
                is_async: asynchronous,
                generator: star.is_some(),
                owner: Owner::Method(lead.mods, star, key.id, marks.question, marks.bang),
            })
        }
    }
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, lead: Lead, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(n)) => after_name(src, state, lead, n),
        Err(StageError::Parse(ParseError::Miss)) => {
            if matches!(lead.form, Form::Method(_, None)) {
                paren_arrow::rollback(state, lead.saved)
            } else {
                failed(ParseError::SyntaxError { offset: lead.q.pos })
            }
        }
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}
