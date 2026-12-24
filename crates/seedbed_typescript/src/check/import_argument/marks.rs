use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_module(span: Span) -> Issue {
    Issue {
        priority: 257,
        span,
    }
}

pub(crate) fn emit_type(span: Span) -> Issue {
    Issue {
        priority: 258,
        span,
    }
}

pub(crate) fn emit_call_type(span: Span) -> Issue {
    Issue {
        priority: 259,
        span,
    }
}

pub(crate) fn emit_arity(span: Span) -> Issue {
    Issue {
        priority: 260,
        span,
    }
}

pub(crate) fn emit_spread(span: Span) -> Issue {
    Issue {
        priority: 261,
        span,
    }
}
