use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_import(span: Span) -> Issue {
    Issue {
        priority: 217,
        span,
    }
}

pub(crate) fn emit_export(span: Span) -> Issue {
    Issue {
        priority: 218,
        span,
    }
}

pub(crate) fn emit_assignment(span: Span) -> Issue {
    Issue {
        priority: 219,
        span,
    }
}

pub(crate) fn emit_default(span: Span) -> Issue {
    Issue {
        priority: 220,
        span,
    }
}

pub(crate) fn emit_namespace(span: Span) -> Issue {
    Issue {
        priority: 221,
        span,
    }
}

pub(crate) fn emit_module(span: Span) -> Issue {
    Issue {
        priority: 222,
        span,
    }
}

pub(crate) fn emit_keyword(span: Span) -> Issue {
    Issue {
        priority: 223,
        span,
    }
}
