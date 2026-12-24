use super::signatures::{has, identifier, parent, starts_receiver};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::read;
use crate::scanner::utf8::scan_source_character;
use crate::text::Span;

pub(super) mod marks;

fn ending(src: &[u8], stop: usize, width: usize) -> Option<Span> {
    let start = if stop < width { 0 } else { stop - width };
    if let Ok(Some(unit)) = scan_source_character(src, start)
        && unit.next == stop
    {
        return Some(Span { start, stop });
    }
    None
}

pub(super) fn last_scalar(src: &[u8], stop: usize) -> Option<Span> {
    if let Some(span) = ending(src, stop, 1) {
        return Some(span);
    }
    if let Some(span) = ending(src, stop, 2) {
        return Some(span);
    }
    if let Some(span) = ending(src, stop, 3) {
        return Some(span);
    }
    ending(src, stop, 4)
}

fn abstract_tag(tag: Tag) -> bool {
    matches!(tag, Tag::AbstractKeyword)
}

pub(super) fn abstract_member(file: &SourceFile, node: Handle) -> bool {
    let mut i = 0;
    while let Some(h) = child(file, node, 0, i) {
        if let Some(info) = header(file, h)
            && abstract_tag(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn setter(file: &SourceFile, key: Span, p: Handle) -> Option<Issue> {
    if let Some(dots) = read(file, p, 3) {
        return Some(marks::emit_setter_rest(dots.span));
    }
    if let Some(q) = read(file, p, 5) {
        return Some(marks::emit_setter_optional(q.span));
    }
    if has(file, p, 7) {
        return Some(marks::emit_setter_default(key));
    }
    None
}

fn end_setter(file: &SourceFile, node: Handle, key: Span, index: usize) -> Option<Issue> {
    if has(file, node, 6) {
        return Some(marks::emit_setter_return(key));
    }
    if let Some(p) = child(file, node, 3, index) {
        return setter(file, key, p);
    }
    None
}

fn starts_this(src: &[u8], file: &SourceFile, node: Handle) -> bool {
    if let Some(first) = child(file, node, 3, 0) {
        return starts_receiver(src, file, first);
    }
    false
}

fn arity(src: &[u8], file: &SourceFile, node: Handle, key: Span, getter: bool) -> Option<Issue> {
    if let Some(params) = items(file, node, 3) {
        if getter {
            if params.count == 0 || (params.count == 1 && starts_this(src, file, node)) {
                return None;
            }
            return Some(marks::emit_getter_arity(key));
        }
        if params.count == 1 {
            return end_setter(file, node, key, 0);
        }
        if params.count == 2 && starts_this(src, file, node) {
            return end_setter(file, node, key, 1);
        }
        return Some(marks::emit_setter_arity(key));
    }
    None
}

fn concrete(tag: Tag) -> bool {
    !matches!(tag, Tag::InterfaceDeclaration | Tag::TypeLiteral)
}

pub(super) fn class_like(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression)
}

fn getter(tag: Tag) -> bool {
    matches!(tag, Tag::GetAccessor)
}

fn accessor(tag: Tag) -> bool {
    matches!(tag, Tag::GetAccessor | Tag::SetAccessor)
}

struct Member {
    node: Handle,
    owner: Tag,
    key: Span,
}

fn shape(src: &[u8], file: &SourceFile, info: &Header, view: Member) -> Option<Issue> {
    let node = view.node;
    let key = view.key;
    let declared = abstract_member(file, node);
    let body = has(file, node, 21);
    if !info.flags.ambient && !declared && !body && concrete(view.owner) {
        if let Some(span) = last_scalar(src, info.span.stop) {
            return Some(marks::emit_missing_body(span));
        }
        return None;
    }
    if declared && body {
        return Some(marks::emit_abstract_body(key));
    }
    if items(file, node, 2).is_some() {
        return Some(marks::emit_type_parameters(key));
    }
    arity(src, file, node, key, getter(info.tag))
}

fn inspect(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    owner: Tag,
) -> Option<Issue> {
    if let Some(key) = read(file, node, 4) {
        if class_like(owner) && identifier(src, &key, Word::Constructor) {
            return Some(marks::emit_constructor_name(key.span));
        }
        return shape(
            src,
            file,
            info,
            Member {
                node,
                owner,
                key: key.span,
            },
        );
    }
    None
}

pub(crate) fn check_accessor_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && accessor(info.tag)
        && let Some(p) = parent(path, 0)
        && let Some(owner) = header(file, p)
    {
        return inspect(src, file, node, &info, owner.tag);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::last_scalar;

    #[test]
    fn missing_body_uses_the_whole_final_character() {
        for text in ["A", "α", "本", "𝒙", "abc;"] {
            let span = last_scalar(text.as_bytes(), text.len()).unwrap();
            assert_eq!(span.stop, text.len());
            assert_eq!(span.start, text.char_indices().next_back().unwrap().0);
        }
        assert!(last_scalar(b"", 0).is_none());
        assert!(last_scalar("𝒙".as_bytes(), 3).is_none());
    }
}
