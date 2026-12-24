use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_repeat_extends(span: Span) -> Issue {
    Issue {
        priority: 112,
        span,
    }
}

pub(crate) fn emit_late_extends(span: Span) -> Issue {
    Issue {
        priority: 113,
        span,
    }
}

pub(crate) fn emit_repeat_implements(span: Span) -> Issue {
    Issue {
        priority: 114,
        span,
    }
}

pub(crate) fn emit_interface_implements(span: Span) -> Issue {
    Issue {
        priority: 115,
        span,
    }
}

pub(crate) fn emit_multiple_bases(span: Span) -> Issue {
    Issue {
        priority: 116,
        span,
    }
}

pub(crate) fn emit_empty(span: Span) -> Issue {
    Issue {
        priority: 117,
        span,
    }
}

pub(crate) fn emit_trailing_comma(span: Span) -> Issue {
    Issue {
        priority: 118,
        span,
    }
}

pub(crate) fn emit_implements_name(span: Span) -> Issue {
    Issue {
        priority: 119,
        span,
    }
}

pub(crate) fn emit_extends_name(span: Span) -> Issue {
    Issue {
        priority: 120,
        span,
    }
}

pub(crate) fn emit_invalid_import(span: Span) -> Issue {
    Issue {
        priority: 121,
        span,
    }
}
