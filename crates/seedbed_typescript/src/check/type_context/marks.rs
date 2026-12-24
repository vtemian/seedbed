use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_mapped_member(span: Span) -> Issue {
    Issue {
        priority: 193,
        span,
    }
}

pub(crate) fn emit_mapped_property(span: Span) -> Issue {
    Issue {
        priority: 194,
        span,
    }
}

pub(crate) fn emit_infer(span: Span) -> Issue {
    Issue {
        priority: 195,
        span,
    }
}
