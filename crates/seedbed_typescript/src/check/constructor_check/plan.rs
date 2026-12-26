use crate::check::observe;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue};
use crate::parser::full::check_view::{Tag, header};

fn owner(k: Tag) -> bool {
    matches!(k, Tag::Constructor)
}

pub(crate) fn check_constructor_check(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(current) = header(file, node)
        && owner(current.tag)
    {
        if let Some(span) = observe::inner_range(file, node, 1) {
            return Some(Issue {
                priority: 102,
                span,
            });
        }
        if let Some(span) = observe::child_span(file, node, 3) {
            return Some(Issue {
                priority: 103,
                span,
            });
        }
    }
    None
}
