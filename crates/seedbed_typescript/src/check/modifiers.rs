use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::roles::locate;
use crate::text::Span;

#[derive(Clone, Copy)]
pub(super) enum Word {
    Public,
    Private,
    Protected,
    Override,
    Static,
    Accessor,
    Readonly,
    Export,
    Default,
    Declare,
    Abstract,
    Async,
    Const,
    Decorator,
    Other,
}

fn access(tag: Tag) -> Word {
    if matches!(tag, Tag::PublicKeyword) {
        return Word::Public;
    }
    if matches!(tag, Tag::PrivateKeyword) {
        return Word::Private;
    }
    if matches!(tag, Tag::ProtectedKeyword) {
        return Word::Protected;
    }
    if matches!(tag, Tag::ConstKeyword) {
        return Word::Const;
    }
    if matches!(tag, Tag::Decorator) {
        return Word::Decorator;
    }
    Word::Other
}

fn outer(tag: Tag) -> Word {
    if matches!(tag, Tag::ExportKeyword) {
        return Word::Export;
    }
    if matches!(tag, Tag::DefaultKeyword) {
        return Word::Default;
    }
    if matches!(tag, Tag::DeclareKeyword) {
        return Word::Declare;
    }
    if matches!(tag, Tag::AsyncKeyword) {
        return Word::Async;
    }
    access(tag)
}

pub(super) fn word(tag: Tag) -> Word {
    if matches!(tag, Tag::OverrideKeyword) {
        return Word::Override;
    }
    if matches!(tag, Tag::StaticKeyword) {
        return Word::Static;
    }
    if matches!(tag, Tag::AccessorKeyword) {
        return Word::Accessor;
    }
    if matches!(tag, Tag::ReadonlyKeyword) {
        return Word::Readonly;
    }
    if matches!(tag, Tag::AbstractKeyword) {
        return Word::Abstract;
    }
    outer(tag)
}

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "Each field records one modifier keyword"
)]
pub(super) struct Seen {
    pub(super) public: bool,
    pub(super) private: bool,
    pub(super) protected: bool,
    pub(super) accessor: bool,
    pub(super) readonly: bool,
    pub(super) export: bool,
    pub(super) default: bool,
    pub(super) declare: bool,
    pub(super) is_abstract: bool,
    pub(super) overriding: Option<Span>,
    pub(super) in_static: Option<Span>,
    pub(super) waits: Option<Span>,
}

pub(super) fn empty() -> Seen {
    Seen {
        public: false,
        private: false,
        protected: false,
        accessor: false,
        readonly: false,
        export: false,
        default: false,
        declare: false,
        is_abstract: false,
        overriding: None,
        in_static: None,
        waits: None,
    }
}

pub(super) fn add(mut seen: Seen, kind: Word, span: Span) -> Seen {
    match kind {
        Word::Public => seen.public = true,
        Word::Private => seen.private = true,
        Word::Protected => seen.protected = true,
        Word::Accessor => seen.accessor = true,
        Word::Readonly => seen.readonly = true,
        Word::Export => seen.export = true,
        Word::Default => seen.default = true,
        Word::Declare => seen.declare = true,
        Word::Abstract => seen.is_abstract = true,
        Word::Override => seen.overriding = Some(span),
        Word::Static => seen.in_static = Some(span),
        Word::Async => seen.waits = Some(span),
        Word::Const | Word::Decorator | Word::Other => {}
    }
    seen
}

pub(super) fn collect(file: &SourceFile, node: Handle) -> Seen {
    let mut seen = empty();
    if let Some(slot) = locate(file, node, 2) {
        let mut i = 0;
        while let Some(entry) = child(file, node, slot, i) {
            let Some(info) = header(file, entry) else {
                break;
            };
            seen = add(seen, word(info.tag), info.span);
            i += 1;
        }
    }
    seen
}
