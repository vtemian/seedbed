use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_constant(span: Span) -> Issue {
    Issue {
        priority: 149,
        span,
    }
}

pub(crate) fn emit_readonly(span: Span) -> Issue {
    Issue {
        priority: 150,
        span,
    }
}

pub(crate) fn emit_accessor(span: Span) -> Issue {
    Issue {
        priority: 151,
        span,
    }
}

pub(crate) fn emit_abstract(span: Span) -> Issue {
    Issue {
        priority: 152,
        span,
    }
}

pub(crate) fn emit_type_member(span: Span) -> Issue {
    Issue {
        priority: 153,
        span,
    }
}

pub(crate) fn emit_class_member(span: Span) -> Issue {
    Issue {
        priority: 154,
        span,
    }
}

pub(crate) fn emit_module_member(span: Span) -> Issue {
    Issue {
        priority: 155,
        span,
    }
}
