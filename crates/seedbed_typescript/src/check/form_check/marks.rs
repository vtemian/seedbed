use crate::parser::full::check_stack::Issue;
use crate::text::Span;

pub(crate) fn emit_import_modifier(span: Span) -> Issue {
    Issue {
        priority: 340,
        span,
    }
}

pub(crate) fn emit_assignment_modifier(span: Span) -> Issue {
    Issue {
        priority: 341,
        span,
    }
}

pub(crate) fn emit_object_accessor(span: Span) -> Issue {
    Issue {
        priority: 342,
        span,
    }
}

pub(crate) fn emit_type_accessor(span: Span) -> Issue {
    Issue {
        priority: 343,
        span,
    }
}

pub(crate) fn emit_unblocked_type(span: Span) -> Issue {
    Issue {
        priority: 344,
        span,
    }
}

pub(crate) fn emit_arrow_line_break(span: Span) -> Issue {
    Issue {
        priority: 345,
        span,
    }
}

pub(crate) fn emit_empty_branch(span: Span) -> Issue {
    Issue {
        priority: 346,
        span,
    }
}

pub(crate) fn emit_catch_initializer(span: Span) -> Issue {
    Issue {
        priority: 347,
        span,
    }
}

pub(crate) fn emit_unnamed_class(span: Span) -> Issue {
    Issue {
        priority: 348,
        span,
    }
}

pub(crate) fn emit_const_assertion(span: Span) -> Issue {
    Issue {
        priority: 349,
        span,
    }
}

pub(crate) fn emit_private_property(span: Span) -> Issue {
    Issue {
        priority: 350,
        span,
    }
}

pub(crate) fn emit_private_method(span: Span) -> Issue {
    Issue {
        priority: 351,
        span,
    }
}
