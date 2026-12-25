use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_enum_member(span: Span) -> Issue {
    Issue {
        priority: 334,
        span,
    }
}

pub(crate) fn emit_class_field(span: Span) -> Issue {
    Issue {
        priority: 335,
        span,
    }
}

pub(crate) fn emit_interface_member(span: Span) -> Issue {
    Issue {
        priority: 336,
        span,
    }
}

pub(crate) fn emit_type_member(span: Span) -> Issue {
    Issue {
        priority: 337,
        span,
    }
}

pub(crate) fn emit_ambient_method(span: Span) -> Issue {
    Issue {
        priority: 338,
        span,
    }
}

pub(crate) fn emit_overload(span: Span) -> Issue {
    Issue {
        priority: 339,
        span,
    }
}
