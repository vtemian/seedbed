use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_placement(span: Span) -> Issue {
    Issue { priority: 78, span }
}

pub(crate) fn emit_constructor(span: Span) -> Issue {
    Issue { priority: 79, span }
}

pub(crate) fn emit_arrow(span: Span) -> Issue {
    Issue { priority: 80, span }
}

pub(crate) fn emit_accessor(span: Span) -> Issue {
    Issue { priority: 81, span }
}
