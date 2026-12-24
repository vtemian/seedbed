use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_object_modifiers(span: Span) -> Issue {
    Issue {
        priority: 104,
        span,
    }
}

pub(crate) fn emit_optional(span: Span) -> Issue {
    Issue {
        priority: 105,
        span,
    }
}

pub(crate) fn emit_definite(span: Span) -> Issue {
    Issue {
        priority: 106,
        span,
    }
}

pub(crate) fn emit_missing_body(span: Span) -> Issue {
    Issue {
        priority: 107,
        span,
    }
}

pub(crate) fn emit_abstract_body(span: Span) -> Issue {
    Issue {
        priority: 108,
        span,
    }
}

pub(crate) fn emit_generator_name(span: Span) -> Issue {
    Issue {
        priority: 109,
        span,
    }
}
