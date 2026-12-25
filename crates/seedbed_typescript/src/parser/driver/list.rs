use crate::parser::reader::Input;
use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::full::{Context, Items, Parsed, Parser, Request};
use crate::parser::named_list::read_named_comma;
use crate::text::Span;

pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) start: usize,
    pub(super) depth: usize,
    pub(super) context: Context,
    pub(super) items: Items,
}

pub(super) fn begin(saved: usize, inner: Request, left: Span) -> Head {
    Head {
        saved,
        start: left.start,
        depth: inner.depth,
        context: inner.context,
        items: Items {
            span: Span {
                start: left.stop,
                stop: left.stop,
            },
            values: Vec::new(),
            trailing_comma: false,
        },
    }
}

pub(super) fn append(mut head: Head, item: Parsed, stop: usize, trailing: bool) -> Head {
    head.items.values.push(item.id);
    head.items.span.stop = stop;
    head.items.trailing_comma = trailing;
    head
}

pub(super) fn comma(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    item: Parsed,
) -> Result<Head, ParseError> {
    comma_at(src, state, head, item, item.span.stop)
}

pub(super) fn comma_at(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    item: Parsed,
    cursor: usize,
) -> Result<Head, ParseError> {
    match read_named_comma(src, state, cursor) {
        Ok(stop) => Ok(append(head, item, stop, true)),
        Err(ParseError::Miss) => Ok(append(head, item, cursor, false)),
        Err(e) => Err(e),
    }
}
