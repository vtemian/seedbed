use super::{parameter, type_parameter_modifiers};
use crate::error::ParseError;
use crate::parser::full::{Items, NodeId, Parser, Request};
use crate::parser::primary::read_identifier_reference;
use crate::parser::reader::Input;

pub(super) struct Lead {
    pub(super) modifiers: Option<Items>,
    pub(super) identifier: NodeId,
    pub(super) start: usize,
    pub(super) stop: usize,
}

pub(super) fn read(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Result<Lead, ParseError> {
    let (modifiers, pos) = type_parameter_modifiers::read(src, state, q)?;
    let id = read_identifier_reference(src, state, Request { pos, ..q })?;
    let start = match &modifiers {
        Some(items) => parameter::start_byte(state, items),
        None => id.span.start,
    };
    Ok(Lead {
        modifiers,
        identifier: id.id,
        start,
        stop: id.span.stop,
    })
}
