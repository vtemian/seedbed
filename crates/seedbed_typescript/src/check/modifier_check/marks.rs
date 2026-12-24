use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_illegal(span: Span) -> Issue {
    Issue {
        priority: 136,
        span,
    }
}

pub(crate) fn emit_duplicate(span: Span) -> Issue {
    Issue {
        priority: 137,
        span,
    }
}

pub(crate) fn emit_visibility(span: Span) -> Issue {
    Issue {
        priority: 138,
        span,
    }
}

pub(crate) fn emit_order(span: Span) -> Issue {
    Issue {
        priority: 139,
        span,
    }
}

pub(crate) fn emit_conflict(span: Span) -> Issue {
    Issue {
        priority: 140,
        span,
    }
}

pub(crate) fn emit_namespace_default(span: Span) -> Issue {
    Issue {
        priority: 141,
        span,
    }
}

pub(crate) fn emit_abstract_owner(span: Span) -> Issue {
    Issue {
        priority: 142,
        span,
    }
}

pub(crate) fn emit_private_visibility(span: Span) -> Issue {
    Issue {
        priority: 143,
        span,
    }
}

pub(crate) fn emit_private_modifier(span: Span) -> Issue {
    Issue {
        priority: 144,
        span,
    }
}

pub(crate) fn emit_async_owner(span: Span) -> Issue {
    Issue {
        priority: 145,
        span,
    }
}

pub(crate) fn emit_async_ambient(span: Span) -> Issue {
    Issue {
        priority: 146,
        span,
    }
}

pub(crate) fn emit_constructor(span: Span) -> Issue {
    Issue {
        priority: 147,
        span,
    }
}

pub(crate) fn emit_parameter(span: Span) -> Issue {
    Issue {
        priority: 148,
        span,
    }
}
