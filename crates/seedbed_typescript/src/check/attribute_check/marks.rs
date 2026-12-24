use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_string(span: Span) -> Issue {
    Issue {
        priority: 262,
        span,
    }
}

pub(crate) fn emit_count(span: Span) -> Issue {
    Issue {
        priority: 263,
        span,
    }
}

pub(crate) fn emit_key(span: Span) -> Issue {
    Issue {
        priority: 264,
        span,
    }
}

pub(crate) fn emit_mode(span: Span) -> Issue {
    Issue {
        priority: 265,
        span,
    }
}

pub(crate) fn emit_type_only(span: Span) -> Issue {
    Issue {
        priority: 266,
        span,
    }
}

pub(crate) fn emit_value_only(span: Span) -> Issue {
    Issue {
        priority: 267,
        span,
    }
}

pub(crate) fn emit_obsolete(span: Span) -> Issue {
    Issue {
        priority: 268,
        span,
    }
}
