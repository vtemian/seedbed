use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{child, header, items};
use crate::text::Span;

pub(crate) fn child_span(file: &SourceFile, node: Handle, slot: usize) -> Option<Span> {
    if let Some(h) = child(file, node, slot, 0)
        && let Some(view) = header(file, h)
    {
        return Some(view.span);
    }
    None
}

pub(crate) fn inner_range(file: &SourceFile, node: Handle, slot: usize) -> Option<Span> {
    if let Some(list) = items(file, node, slot) {
        if let Some(first) = child_span(file, node, slot) {
            return Some(Span {
                start: first.start,
                stop: list.span.stop,
            });
        }
        return Some(list.span);
    }
    None
}
