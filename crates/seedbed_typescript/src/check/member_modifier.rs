use super::accessor_check::class_like;
use super::modifiers::{Word, word};
use super::operand::token_at;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header, items};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;

fn constructor(tag: Tag) -> bool {
    matches!(tag, Tag::Constructor)
}

fn constant(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Span> {
    if let Some(key) = read(file, node, 4) {
        return Some(key.span);
    }
    if constructor(info.tag)
        && let Some(slot) = locate(file, node, 2)
        && let Some(list) = items(file, node, slot)
        && let Some(last) = token_at(src, file, list.span.stop)
    {
        return Some(Span {
            start: info.span.start,
            stop: last.stop,
        });
    }
    None
}

fn separate(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::TypeParameter
            | Tag::IndexSignature
            | Tag::ClassStaticBlockDeclaration
            | Tag::PropertyAssignment
            | Tag::ShorthandPropertyAssignment
            | Tag::NamespaceExportDeclaration
    )
}

fn type_member(tag: Tag) -> bool {
    matches!(tag, Tag::PropertySignature | Tag::MethodSignature)
}

fn property(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyDeclaration)
}

fn immutable(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::PropertyDeclaration | Tag::PropertySignature | Tag::Parameter
    )
}

fn abstractable(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ClassDeclaration
            | Tag::ConstructorType
            | Tag::MethodDeclaration
            | Tag::PropertyDeclaration
            | Tag::GetAccessor
            | Tag::SetAccessor
    )
}

fn module_scope(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile | Tag::ModuleBlock)
}

struct Place<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
    owner: Handle,
    info: Header,
    outer: Tag,
}

fn placed(place: &Place<'_>, kind: Word, span: Span) -> Option<Issue> {
    let tag = place.info.tag;
    match kind {
        Word::Const => {
            if class_like(place.outer)
                && let Some(key) = constant(place.src, place.file, place.owner, &place.info)
            {
                return Some(marks::emit_constant(key));
            }
        }
        Word::Readonly => {
            if !immutable(tag) {
                return Some(marks::emit_readonly(span));
            }
        }
        Word::Accessor => {
            if !property(tag) {
                return Some(marks::emit_accessor(span));
            }
        }
        Word::Abstract => {
            if !abstractable(tag) {
                return Some(marks::emit_abstract(span));
            }
        }
        Word::Export => {
            if class_like(place.outer) {
                return Some(marks::emit_class_member(span));
            }
        }
        Word::Declare => {
            if class_like(place.outer) && !property(tag) {
                return Some(marks::emit_class_member(span));
            }
        }
        Word::Static | Word::Public | Word::Private | Word::Protected => {
            if module_scope(place.outer) {
                return Some(marks::emit_module_member(span));
            }
        }
        Word::Override | Word::Default | Word::Async | Word::Decorator | Word::Other => {}
    }
    None
}

fn readonly(kind: Word) -> bool {
    matches!(kind, Word::Readonly)
}

fn decorator(kind: Word) -> bool {
    matches!(kind, Word::Decorator)
}

fn modifier(path: &Stack) -> bool {
    if let Some(frame) = path.ancestor(0) {
        return frame.role.0 == 2;
    }
    false
}

pub(crate) fn check_member_modifier(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if modifier(path)
        && let Some(info) = header(file, node)
        && let Some(owner) = parent(path, 0)
        && let Some(holder) = header(file, owner)
        && let Some(above) = parent(path, 1)
        && let Some(outer) = header(file, above)
    {
        let kind = word(info.tag);
        if decorator(kind) || separate(holder.tag) {
            return None;
        }
        if type_member(holder.tag) && !readonly(kind) {
            return Some(marks::emit_type_member(info.span));
        }
        let place = Place {
            src,
            file,
            owner,
            info: holder,
            outer: outer.tag,
        };
        return placed(&place, kind, info.span);
    }
    None
}
