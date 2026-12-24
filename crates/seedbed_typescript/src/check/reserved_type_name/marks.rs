use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_class(span: Span) -> Issue {
    Issue {
        priority: 180,
        span,
    }
}

pub(crate) fn emit_enum(span: Span) -> Issue {
    Issue {
        priority: 181,
        span,
    }
}

pub(crate) fn emit_interface(span: Span) -> Issue {
    Issue {
        priority: 182,
        span,
    }
}

pub(crate) fn emit_alias(span: Span) -> Issue {
    Issue {
        priority: 183,
        span,
    }
}
