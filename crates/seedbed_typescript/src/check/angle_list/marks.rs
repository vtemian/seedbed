use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_empty_parameters(span: Span) -> Issue {
    Issue {
        priority: 184,
        span,
    }
}

pub(crate) fn emit_empty_arguments(span: Span) -> Issue {
    Issue {
        priority: 185,
        span,
    }
}

pub(crate) fn emit_trailing_arguments(span: Span) -> Issue {
    Issue {
        priority: 186,
        span,
    }
}
