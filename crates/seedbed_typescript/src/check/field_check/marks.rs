use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_constructor_name(span: Span) -> Issue {
    Issue {
        priority: 124,
        span,
    }
}

pub(crate) fn emit_optional_accessor(span: Span) -> Issue {
    Issue {
        priority: 125,
        span,
    }
}

pub(crate) fn emit_interface_initializer(span: Span) -> Issue {
    Issue {
        priority: 126,
        span,
    }
}

pub(crate) fn emit_type_initializer(span: Span) -> Issue {
    Issue {
        priority: 127,
        span,
    }
}

pub(crate) fn emit_definite_initializer(span: Span) -> Issue {
    Issue {
        priority: 128,
        span,
    }
}

pub(crate) fn emit_definite_type(span: Span) -> Issue {
    Issue {
        priority: 129,
        span,
    }
}

pub(crate) fn emit_definite_context(span: Span) -> Issue {
    Issue {
        priority: 130,
        span,
    }
}
