use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_rest_last(span: Span) -> Issue {
    Issue { priority: 70, span }
}

pub(crate) fn emit_rest_comma(span: Span) -> Issue {
    Issue { priority: 71, span }
}

pub(crate) fn emit_rest_optional(span: Span) -> Issue {
    Issue { priority: 72, span }
}

pub(crate) fn emit_rest_initializer(span: Span) -> Issue {
    Issue { priority: 73, span }
}

pub(crate) fn emit_optional_initializer(span: Span) -> Issue {
    Issue { priority: 74, span }
}

pub(crate) fn emit_required_after_optional(span: Span) -> Issue {
    Issue { priority: 75, span }
}

pub(crate) fn emit_binding_optional(span: Span) -> Issue {
    Issue { priority: 76, span }
}

pub(crate) fn emit_bodyless_default(span: Span) -> Issue {
    Issue { priority: 77, span }
}
