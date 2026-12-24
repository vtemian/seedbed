use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_readonly(span: Span) -> Issue {
    Issue {
        priority: 209,
        span,
    }
}

pub(crate) fn emit_symbol(span: Span) -> Issue {
    Issue {
        priority: 210,
        span,
    }
}

pub(crate) fn emit_binding(span: Span) -> Issue {
    Issue {
        priority: 211,
        span,
    }
}

pub(crate) fn emit_variable(span: Span) -> Issue {
    Issue {
        priority: 212,
        span,
    }
}

pub(crate) fn emit_constant(span: Span) -> Issue {
    Issue {
        priority: 213,
        span,
    }
}

pub(crate) fn emit_class_property(span: Span) -> Issue {
    Issue {
        priority: 214,
        span,
    }
}

pub(crate) fn emit_property(span: Span) -> Issue {
    Issue {
        priority: 215,
        span,
    }
}

pub(crate) fn emit_placement(span: Span) -> Issue {
    Issue {
        priority: 216,
        span,
    }
}
