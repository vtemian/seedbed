use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_ambient(span: Span) -> Issue {
    Issue {
        priority: 110,
        span,
    }
}

pub(crate) fn emit_missing_body(span: Span) -> Issue {
    Issue {
        priority: 111,
        span,
    }
}
