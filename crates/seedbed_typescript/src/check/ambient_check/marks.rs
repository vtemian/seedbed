use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_declare(span: Span) -> Issue {
    Issue {
        priority: 224,
        span,
    }
}

pub(crate) fn emit_implementation(span: Span) -> Issue {
    Issue {
        priority: 225,
        span,
    }
}

pub(crate) fn emit_statement(span: Span) -> Issue {
    Issue {
        priority: 226,
        span,
    }
}

pub(crate) fn emit_initializer(span: Span) -> Issue {
    Issue {
        priority: 227,
        span,
    }
}

pub(crate) fn emit_constant(span: Span) -> Issue {
    Issue {
        priority: 228,
        span,
    }
}

pub(crate) fn emit_redundant(span: Span) -> Issue {
    Issue {
        priority: 229,
        span,
    }
}

pub(crate) fn emit_assignment(span: Span) -> Issue {
    Issue {
        priority: 230,
        span,
    }
}
