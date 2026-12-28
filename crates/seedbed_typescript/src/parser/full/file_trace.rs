use alloc::vec::Vec;

use crate::error::ParseError;
use crate::parser::reader;
use crate::text::Span;
use crate::token::Token;
use crate::trace::Trace;

fn duplicate(item: &Token) -> Token {
    Token {
        kind: item.kind,
        span: item.span,
        leading: reader::join(Vec::with_capacity(item.leading.len()), &item.leading),
        goal: item.goal,
        flags: item.flags,
    }
}

pub(super) fn append(prior: &Trace, out: &mut Trace, tokens: Span) -> Result<(), ParseError> {
    let mut i = tokens.start;
    while i < tokens.stop {
        let Some(item) = prior.token(i) else {
            return Err(ParseError::Miss);
        };
        out.push(duplicate(item))?;
        i += 1;
    }
    Ok(())
}
