use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_required(span: Span) -> Issue {
    Issue {
        priority: 171,
        span,
    }
}

pub(crate) fn emit_constraint(span: Span) -> Issue {
    Issue {
        priority: 172,
        span,
    }
}

pub(crate) fn emit_reserved(span: Span) -> Issue {
    Issue {
        priority: 173,
        span,
    }
}

pub(crate) fn emit_duplicate(span: Span) -> Issue {
    Issue {
        priority: 174,
        span,
    }
}

pub(crate) fn emit_modifier(span: Span) -> Issue {
    Issue {
        priority: 175,
        span,
    }
}

pub(crate) fn emit_variance(span: Span) -> Issue {
    Issue {
        priority: 176,
        span,
    }
}

pub(crate) fn emit_constant(span: Span) -> Issue {
    Issue {
        priority: 177,
        span,
    }
}

pub(crate) fn emit_repeated(span: Span) -> Issue {
    Issue {
        priority: 178,
        span,
    }
}

pub(crate) fn emit_order(span: Span) -> Issue {
    Issue {
        priority: 179,
        span,
    }
}
