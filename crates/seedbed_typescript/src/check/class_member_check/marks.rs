use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_prototype(span: Span) -> Issue {
    Issue {
        priority: 156,
        span,
    }
}

pub(crate) fn emit_accessor_abstract(span: Span) -> Issue {
    Issue {
        priority: 157,
        span,
    }
}

pub(crate) fn emit_accessor_visibility(span: Span) -> Issue {
    Issue {
        priority: 158,
        span,
    }
}
