use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_quoted(span: Span) -> Issue {
    Issue {
        priority: 231,
        span,
    }
}

pub(crate) fn emit_global(span: Span) -> Issue {
    Issue {
        priority: 232,
        span,
    }
}

pub(crate) fn emit_augmentation(span: Span) -> Issue {
    Issue {
        priority: 233,
        span,
    }
}

pub(crate) fn emit_relative(span: Span) -> Issue {
    Issue {
        priority: 234,
        span,
    }
}

pub(crate) fn emit_nested(span: Span) -> Issue {
    Issue {
        priority: 235,
        span,
    }
}

pub(crate) fn emit_exported(span: Span) -> Issue {
    Issue {
        priority: 236,
        span,
    }
}

pub(crate) fn emit_pattern(span: Span) -> Issue {
    Issue {
        priority: 237,
        span,
    }
}

pub(crate) fn emit_relative_reference(span: Span) -> Issue {
    Issue {
        priority: 238,
        span,
    }
}

pub(crate) fn emit_augmentation_import(span: Span) -> Issue {
    Issue {
        priority: 239,
        span,
    }
}

pub(crate) fn emit_augmentation_export(span: Span) -> Issue {
    Issue {
        priority: 240,
        span,
    }
}
