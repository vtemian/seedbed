use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_external_import(span: Span) -> Issue {
    Issue {
        priority: 241,
        span,
    }
}

pub(crate) fn emit_reexport(span: Span) -> Issue {
    Issue {
        priority: 242,
        span,
    }
}

pub(crate) fn emit_local_export(span: Span) -> Issue {
    Issue {
        priority: 243,
        span,
    }
}

pub(crate) fn emit_assignment(span: Span) -> Issue {
    Issue {
        priority: 244,
        span,
    }
}

pub(crate) fn emit_default(span: Span) -> Issue {
    Issue {
        priority: 245,
        span,
    }
}

pub(crate) fn emit_nested(span: Span) -> Issue {
    Issue {
        priority: 246,
        span,
    }
}

pub(crate) fn emit_script(span: Span) -> Issue {
    Issue {
        priority: 247,
        span,
    }
}

pub(crate) fn emit_declaration(span: Span) -> Issue {
    Issue {
        priority: 248,
        span,
    }
}
