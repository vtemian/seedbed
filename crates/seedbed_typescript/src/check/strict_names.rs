use super::container::top_level;
use super::operand::token_at;
use super::operator;
use super::site::role;
use super::strict::strict;
use super::write::{assigns, writes};
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, Spelling, read as key, word};
use crate::parser::full::check_stack::{Frame, Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::read;
use crate::text::Span;

pub struct Hits {
    pub reserved: Option<Span>,
    pub contextual: Option<Span>,
    pub restricted: Option<Span>,
    pub with_statement: Option<Span>,
    pub delete_identifier: Option<Span>,
    pub labelled_declaration: Option<Span>,
}

fn empty() -> Hits {
    Hits {
        reserved: None,
        contextual: None,
        restricted: None,
        with_statement: None,
        delete_identifier: None,
        labelled_declaration: None,
    }
}

#[derive(Clone, Copy)]
enum Site {
    Name,
    With,
    Delete,
    Label,
    Other,
}

fn site(tag: Tag) -> Site {
    if matches!(tag, Tag::Identifier) {
        return Site::Name;
    }
    if matches!(tag, Tag::WithStatement) {
        return Site::With;
    }
    if matches!(tag, Tag::DeleteExpression) {
        return Site::Delete;
    }
    if matches!(tag, Tag::LabeledStatement) {
        return Site::Label;
    }
    Site::Other
}

fn future(src: &[u8], name: Key) -> bool {
    word(src, name, b"implements")
        || word(src, name, b"interface")
        || word(src, name, b"let")
        || word(src, name, b"package")
        || word(src, name, b"private")
        || word(src, name, b"protected")
        || word(src, name, b"public")
        || word(src, name, b"static")
        || word(src, name, b"yield")
}

fn restricted_word(src: &[u8], name: Key) -> bool {
    word(src, name, b"eval") || word(src, name, b"arguments")
}

enum Owner {
    Named,
    Right,
    Renamed,
    Always,
    Never,
}

fn owner(tag: Tag) -> Owner {
    if matches!(
        tag,
        Tag::PropertyDeclaration
            | Tag::PropertySignature
            | Tag::MethodDeclaration
            | Tag::MethodSignature
            | Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::EnumMember
            | Tag::PropertyAssignment
            | Tag::PropertyAccessExpression
    ) {
        return Owner::Named;
    }
    if matches!(tag, Tag::QualifiedName) {
        return Owner::Right;
    }
    if matches!(tag, Tag::BindingElement | Tag::ImportSpecifier) {
        return Owner::Renamed;
    }
    if matches!(
        tag,
        Tag::ExportSpecifier
            | Tag::JsxAttribute
            | Tag::JsxSelfClosingElement
            | Tag::JsxOpeningElement
            | Tag::JsxClosingElement
    ) {
        return Owner::Always;
    }
    Owner::Never
}

fn excluded(file: &SourceFile, frame: Frame) -> bool {
    if let Some(info) = header(file, frame.parent) {
        return match owner(info.tag) {
            Owner::Named => role(frame.role, 4),
            Owner::Right => role(frame.role, 73),
            Owner::Renamed => role(frame.role, 46),
            Owner::Always => true,
            Owner::Never => false,
        };
    }
    false
}

fn outside(file: &SourceFile, path: &Stack) -> bool {
    if let Some(frame) = path.ancestor(0) {
        return !excluded(file, frame);
    }
    true
}

fn awaits(place: &Place<'_>, info: &Header, name: Key) -> bool {
    word(place.src, name, b"await")
        && (info.flags.await_context || (place.external && top_level(place.file, place.path)))
}

fn yields(src: &[u8], info: &Header, name: Key) -> bool {
    info.flags.yield_context && word(src, name, b"yield")
}

fn declares(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclaration | Tag::BindingElement)
}

fn functional(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Parameter | Tag::FunctionDeclaration | Tag::FunctionExpression
    )
}

fn binding(info: &Header) -> bool {
    declares(info.tag) || (functional(info.tag) && !info.flags.ambient)
}

fn bound(file: &SourceFile, path: &Stack) -> bool {
    if let Some(frame) = path.ancestor(0)
        && let Some(info) = header(file, frame.parent)
    {
        if role(frame.role, 4) {
            return binding(&info);
        }
        if role(frame.role, 107) {
            return writes(file, frame.parent, info.tag);
        }
        if role(frame.role, 72) {
            return assigns(file, frame.parent, info.tag);
        }
    }
    false
}

struct Place<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
    node: Handle,
    path: &'a Stack,
    external: bool,
}

fn is_strict(place: &Place<'_>) -> bool {
    strict(
        place.src,
        place.file,
        place.node,
        place.path,
        place.external,
    )
}

fn contextual(place: &Place<'_>, info: &Header, name: Key) -> Hits {
    if future(place.src, name) && is_strict(place) {
        return Hits {
            reserved: Some(info.span),
            ..empty()
        };
    }
    if awaits(place, info, name) || yields(place.src, info, name) {
        return Hits {
            contextual: Some(info.span),
            ..empty()
        };
    }
    empty()
}

fn restricted(place: &Place<'_>, span: Span) -> Hits {
    if bound(place.file, place.path) && is_strict(place) {
        return Hits {
            restricted: Some(span),
            ..empty()
        };
    }
    empty()
}

fn identifier(place: &Place<'_>, info: &Header) -> Hits {
    if let Some(name) = key(place.src, info.span, Spelling::Scalar) {
        if restricted_word(place.src, name) {
            return restricted(place, info.span);
        }
        if !info.flags.ambient && outside(place.file, place.path) {
            return contextual(place, info, name);
        }
    }
    empty()
}

fn declaration(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::FunctionDeclaration
            | Tag::ClassDeclaration
            | Tag::InterfaceDeclaration
            | Tag::TypeAliasDeclaration
            | Tag::EnumDeclaration
            | Tag::ModuleDeclaration
            | Tag::ImportDeclaration
            | Tag::ImportEqualsDeclaration
            | Tag::ExportDeclaration
            | Tag::ExportAssignment
            | Tag::NamespaceExportDeclaration
            | Tag::VariableStatement
    )
}

fn simple(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn labelled(file: &SourceFile, node: Handle) -> Hits {
    if let Some(statement) = read(file, node, 28)
        && declaration(statement.tag)
        && let Some(label) = read(file, node, 34)
    {
        return Hits {
            labelled_declaration: Some(label.span),
            ..empty()
        };
    }
    empty()
}

fn deleted(file: &SourceFile, node: Handle) -> Hits {
    if let Some(name) = read(file, node, 10)
        && simple(name.tag)
    {
        return Hits {
            delete_identifier: Some(name.span),
            ..empty()
        };
    }
    empty()
}

fn statement(place: &Place<'_>, kind: Site, span: Span) -> Hits {
    match kind {
        Site::With => Hits {
            with_statement: token_at(place.src, place.file, span.start),
            ..empty()
        },
        Site::Delete => deleted(place.file, place.node),
        Site::Label => labelled(place.file, place.node),
        Site::Name | Site::Other => empty(),
    }
}

fn located(place: &Place<'_>, info: &Header) -> Hits {
    let kind = site(info.tag);
    if matches!(kind, Site::Name) {
        return identifier(place, info);
    }
    if matches!(kind, Site::With | Site::Delete | Site::Label) && is_strict(place) {
        return statement(place, kind, info.span);
    }
    empty()
}

pub(crate) fn check_strict_names_in(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    context: (&Stack, bool),
) -> Hits {
    let (path, external) = context;
    let place = Place {
        src,
        file,
        node,
        path,
        external,
    };
    located(&place, info)
}

pub(crate) fn check_strict_names(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Hits {
    check_strict_names_in(src, file, node, info, (path, file.indicator().is_some()))
}

pub(crate) fn strict_delete(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    context: (&Stack, bool),
) -> Option<Span> {
    let (path, external) = context;
    if simple(info.tag)
        && operator::deleted(operator::outside(file, path))
        && strict(src, file, node, path, external)
    {
        return Some(info.span);
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::full::{FileKind, checked};

    fn violation(source: &str, kind: FileKind) -> (usize, usize, usize) {
        let Err(checked::Error::Violation(hit)) = checked::read(source.as_bytes(), kind, 128, 128)
        else {
            panic!("expected an error for {source}")
        };
        (hit.priority, hit.span.start, hit.span.stop)
    }

    #[test]
    fn typescript_uses_the_indicator_for_the_whole_file() {
        for kind in [FileKind::Ts, FileKind::Tsx] {
            assert!(checked::read(b"var eval;", kind, 128, 128).is_ok());
            assert!(checked::read(b"with(x){}", kind, 128, 128).is_ok());
            assert_eq!(violation("delete x;", kind), (34, 7, 8));
            assert_eq!(violation("var eval;export {}", kind), (4, 4, 8));
            assert_eq!(violation("with(x){}export {}", kind), (5, 0, 4));
            assert_eq!(violation("delete x;export {}", kind), (6, 7, 8));
        }
    }
}
