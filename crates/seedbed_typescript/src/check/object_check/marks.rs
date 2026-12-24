use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_duplicate_data(span: Span) -> Issue {
    Issue { priority: 57, span }
}

pub(crate) fn emit_duplicate_method(span: Span) -> Issue {
    Issue { priority: 58, span }
}

pub(crate) fn emit_duplicate_accessor(span: Span) -> Issue {
    Issue { priority: 59, span }
}

pub(crate) fn emit_conflict(span: Span) -> Issue {
    Issue { priority: 60, span }
}
