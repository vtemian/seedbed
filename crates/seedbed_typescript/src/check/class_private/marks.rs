use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_static_instance(span: Span) -> Issue {
    Issue {
        priority: 122,
        span,
    }
}

pub(crate) fn emit_duplicate(span: Span) -> Issue {
    Issue {
        priority: 123,
        span,
    }
}
