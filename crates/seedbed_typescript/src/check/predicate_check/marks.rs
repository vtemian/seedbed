use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_placement(span: Span) -> Issue {
    Issue {
        priority: 196,
        span,
    }
}

pub(crate) fn emit_rest(span: Span) -> Issue {
    Issue {
        priority: 197,
        span,
    }
}

pub(crate) fn emit_binding(span: Span) -> Issue {
    Issue {
        priority: 198,
        span,
    }
}

pub(crate) fn emit_missing(span: Span) -> Issue {
    Issue {
        priority: 199,
        span,
    }
}
