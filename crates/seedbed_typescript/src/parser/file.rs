use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::Parser;
use crate::parser::statement::parse_statement;
use crate::text::Span;
use crate::tree::Items;

pub fn parse_file(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Items, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let remaining = depth - 1;
    let mut values = Vec::new();
    let mut stop = pos;
    loop {
        match parse_statement(src, state, stop, remaining) {
            Ok(statement) => {
                values.push(statement.id);
                stop = statement.span.stop;
            }
            Err(ParseError::Miss) => {
                return Ok(Items {
                    span: Span { start: pos, stop },
                    values,
                    trailing_comma: false,
                });
            }
            Err(e) => return Err(e),
        }
    }
}
