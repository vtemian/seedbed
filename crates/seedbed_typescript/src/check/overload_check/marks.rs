use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_visibility(span: Span) -> Issue {
    Issue {
        priority: 159,
        span,
    }
}

pub(crate) fn emit_optional(span: Span) -> Issue {
    Issue {
        priority: 160,
        span,
    }
}

pub(crate) fn emit_abstract(span: Span) -> Issue {
    Issue {
        priority: 161,
        span,
    }
}

pub(crate) fn emit_static(span: Span) -> Issue {
    Issue {
        priority: 162,
        span,
    }
}

pub(crate) fn emit_name(span: Span) -> Issue {
    Issue {
        priority: 163,
        span,
    }
}

pub(crate) fn emit_constructor(span: Span) -> Issue {
    Issue {
        priority: 164,
        span,
    }
}

pub(crate) fn emit_missing(span: Span) -> Issue {
    Issue {
        priority: 165,
        span,
    }
}

pub(crate) fn emit_consecutive(span: Span) -> Issue {
    Issue {
        priority: 166,
        span,
    }
}

pub(crate) fn emit_multiple_constructors(span: Span) -> Issue {
    Issue {
        priority: 167,
        span,
    }
}

pub(crate) fn emit_multiple_functions(span: Span) -> Issue {
    Issue {
        priority: 168,
        span,
    }
}

pub(crate) fn emit_export(span: Span) -> Issue {
    Issue {
        priority: 169,
        span,
    }
}

pub(crate) fn emit_ambient(span: Span) -> Issue {
    Issue {
        priority: 170,
        span,
    }
}
