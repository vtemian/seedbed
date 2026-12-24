use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_type_default(span: Span) -> Issue {
    Issue {
        priority: 249,
        span,
    }
}

pub(crate) fn emit_defer_default(span: Span) -> Issue {
    Issue {
        priority: 250,
        span,
    }
}

pub(crate) fn emit_defer_named(span: Span) -> Issue {
    Issue {
        priority: 251,
        span,
    }
}

pub(crate) fn emit_type_import(span: Span) -> Issue {
    Issue {
        priority: 252,
        span,
    }
}

pub(crate) fn emit_type_export(span: Span) -> Issue {
    Issue {
        priority: 253,
        span,
    }
}

pub(crate) fn emit_type_alias(span: Span) -> Issue {
    Issue {
        priority: 254,
        span,
    }
}

pub(crate) fn emit_string_export(span: Span) -> Issue {
    Issue {
        priority: 255,
        span,
    }
}

pub(crate) fn emit_declare(span: Span) -> Issue {
    Issue {
        priority: 256,
        span,
    }
}
