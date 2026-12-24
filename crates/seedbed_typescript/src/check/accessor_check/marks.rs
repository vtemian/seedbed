use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_type_parameters(span: Span) -> Issue {
    Issue { priority: 92, span }
}

pub(crate) fn emit_getter_arity(span: Span) -> Issue {
    Issue { priority: 93, span }
}

pub(crate) fn emit_setter_arity(span: Span) -> Issue {
    Issue { priority: 94, span }
}

pub(crate) fn emit_setter_return(span: Span) -> Issue {
    Issue { priority: 95, span }
}

pub(crate) fn emit_setter_rest(span: Span) -> Issue {
    Issue { priority: 96, span }
}

pub(crate) fn emit_setter_optional(span: Span) -> Issue {
    Issue { priority: 97, span }
}

pub(crate) fn emit_setter_default(span: Span) -> Issue {
    Issue { priority: 98, span }
}

pub(crate) fn emit_missing_body(span: Span) -> Issue {
    Issue { priority: 99, span }
}

pub(crate) fn emit_abstract_body(span: Span) -> Issue {
    Issue {
        priority: 100,
        span,
    }
}

pub(crate) fn emit_constructor_name(span: Span) -> Issue {
    Issue {
        priority: 101,
        span,
    }
}
