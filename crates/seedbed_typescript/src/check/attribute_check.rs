use super::import_argument::target;
use super::module_placement::flag;
use super::operand::{self, token_at};
use super::signatures::parent;
use super::site::token;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

enum Site {
    Call,
    Entry,
    List,
    Other,
}

fn site(tag: Tag) -> Site {
    if matches!(tag, Tag::CallExpression) {
        return Site::Call;
    }
    if matches!(tag, Tag::ImportAttribute) {
        return Site::Entry;
    }
    if matches!(tag, Tag::ImportAttributes) {
        return Site::List;
    }
    Site::Other
}

enum Mode {
    Valid,
    Plain,
    Count,
    Key(Span),
    Value(Span),
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn template(tag: Tag) -> bool {
    matches!(tag, Tag::NoSubstitutionTemplateLiteral)
}

fn import_type(tag: Tag) -> bool {
    matches!(tag, Tag::ImportType)
}

fn object(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

fn assignment(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyAssignment)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn exporting(tag: Tag) -> bool {
    matches!(tag, Tag::ExportDeclaration)
}

fn importing(tag: Tag) -> bool {
    matches!(tag, Tag::ImportDeclaration)
}

fn clause(tag: Tag) -> bool {
    matches!(tag, Tag::ImportClause)
}

fn literal(tag: Tag) -> bool {
    text(tag) || template(tag)
}

fn says(src: &[u8], info: &Header, expected: &[u8]) -> bool {
    if text(info.tag) {
        return spells(src, info.span, Spelling::Quoted, expected);
    }
    spells(src, info.span, Spelling::Template, expected)
}

fn chosen(src: &[u8], file: &SourceFile, entry: Handle) -> Mode {
    if let Some(value) = read(file, entry, 77)
        && literal(value.tag)
    {
        if says(src, &value, b"import") || says(src, &value, b"require") {
            return Mode::Valid;
        }
        return Mode::Value(value.span);
    }
    Mode::Plain
}

fn single(src: &[u8], file: &SourceFile, entry: Handle) -> Mode {
    if let Some(name) = read(file, entry, 4)
        && literal(name.tag)
    {
        if says(src, &name, b"resolution-mode") {
            return chosen(src, file, entry);
        }
        return Mode::Key(name.span);
    }
    Mode::Plain
}

fn mode(src: &[u8], file: &SourceFile, node: Handle) -> Mode {
    if let Some(entry) = child(file, node, 1, 0)
        && child(file, node, 1, 1).is_none()
    {
        return single(src, file, entry);
    }
    Mode::Count
}

fn valid(found: &Mode) -> bool {
    matches!(found, Mode::Valid)
}

fn type_clause(file: &SourceFile, entry: Handle) -> bool {
    match header(file, entry) {
        Some(info) if clause(info.tag) => flag(file, entry, 0),
        Some(_) | None => false,
    }
}

fn type_only(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if exporting(tag) {
        return flag(file, node, 1);
    }
    if importing(tag)
        && let Some(entry) = first(file, node, 50)
    {
        return type_clause(file, entry);
    }
    false
}

fn asserted(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::KwAssert))
}

fn overridden(found: &Mode, span: Span) -> Option<Issue> {
    match found {
        Mode::Count => Some(marks::emit_count(span)),
        Mode::Key(at) => Some(marks::emit_key(*at)),
        Mode::Value(at) => Some(marks::emit_mode(*at)),
        Mode::Valid | Mode::Plain => None,
    }
}

fn listed(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    if let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
    {
        let found = mode(src, file, node);
        let typed = type_only(file, owner, outer.tag);
        if typed && valid(&found) {
            return None;
        }
        if asserted(token(file, node)) {
            if let Some(span) = token_at(src, file, info.span.start) {
                return Some(marks::emit_obsolete(span));
            }
            return None;
        }
        if import_type(outer.tag) {
            return overridden(&found, info.span);
        }
        if typed {
            return Some(marks::emit_type_only(info.span));
        }
        if valid(&found) {
            return Some(marks::emit_value_only(info.span));
        }
    }
    None
}

fn entry(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Option<Issue> {
    if let Some(owner) = parent(path, 1)
        && let Some(outer) = header(file, owner)
        && !import_type(outer.tag)
        && let Some(value) = first(file, node, 77)
        && let Some(info) = header(file, value)
        && !text(info.tag)
        && let Some(span) = operand::span(src, file, value)
    {
        return Some(marks::emit_string(span));
    }
    None
}

fn assert_name(src: &[u8], file: &SourceFile, property: Handle) -> Option<Span> {
    if let Some(info) = header(file, property)
        && assignment(info.tag)
        && let Some(name) = read(file, property, 4)
        && identifier(name.tag)
        && spells(src, name.span, Spelling::Scalar, b"assert")
    {
        return Some(name.span);
    }
    None
}

fn first_assert(src: &[u8], file: &SourceFile, options: Handle) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, options, 0, i) {
        if let Some(span) = assert_name(src, file, entry) {
            return Some(span);
        }
        i += 1;
    }
    None
}

fn called(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(slot) = locate(file, node, 13)
        && let Some(options) = child(file, node, slot, 1)
        && let Some(info) = header(file, options)
        && object(info.tag)
        && target(src, file, node)
        && let Some(span) = first_assert(src, file, options)
    {
        return Some(marks::emit_obsolete(span));
    }
    None
}

pub(crate) fn check_attribute_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        return match site(info.tag) {
            Site::Call => called(src, file, node),
            Site::Entry => entry(src, file, node, path),
            Site::List => listed(src, file, node, &info, path),
            Site::Other => None,
        };
    }
    None
}
