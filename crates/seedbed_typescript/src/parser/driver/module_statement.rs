use super::{Step, failed, publish};
use crate::error::ParseError;
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::jump;
use crate::parser::reader::Input;
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) struct Lead {
    pub(super) q: Request,
    pub(super) saved: usize,
    pub(super) start: usize,
}

pub(super) fn scope(context: Context, exported: bool) -> Context {
    if exported {
        Context {
            await_context: true,
            ..context
        }
    } else {
        context
    }
}

pub(super) fn rollback(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

pub(super) fn finish(
    src: Input<'_, '_>,
    state: &mut Parser,
    (lead, exported): (Lead, bool),
    kind: Kind,
    pos: usize,
) -> Step {
    let q = Request {
        pos,
        context: scope(lead.q.context, exported),
        ..lead.q
    };
    let stop = match jump::read_checked_stop(src, state, q) {
        Ok(stop) => stop,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop,
            },
            context: lead.q.context,
            kind,
        },
    )
}
