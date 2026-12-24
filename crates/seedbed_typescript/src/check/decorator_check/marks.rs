use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_placement(span: Span) -> Issue {
    Issue {
        priority: 132,
        span,
    }
}

pub(crate) fn emit_overload(span: Span) -> Issue {
    Issue {
        priority: 133,
        span,
    }
}

pub(crate) fn emit_export_sides(span: Span) -> Issue {
    Issue {
        priority: 134,
        span,
    }
}

pub(crate) fn emit_expression(span: Span) -> Issue {
    Issue {
        priority: 135,
        span,
    }
}
