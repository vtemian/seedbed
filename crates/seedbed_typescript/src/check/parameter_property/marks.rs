use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_owner(span: Span) -> Issue {
    Issue { priority: 82, span }
}

pub(crate) fn emit_name(span: Span) -> Issue {
    Issue { priority: 83, span }
}

pub(crate) fn emit_pattern(span: Span) -> Issue {
    Issue { priority: 84, span }
}

pub(crate) fn emit_rest(span: Span) -> Issue {
    Issue { priority: 85, span }
}
