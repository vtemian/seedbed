use super::ambient_check::declared;
use super::external::specifier;
use super::module_placement::flag;
use super::operand::token_at;
use super::signatures::{has, parent};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, Value, child, field, header};
use crate::parser::full::roles::{first, locate, read};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

enum Shape {
    Clause,
    Import,
    Alias,
    Export,
    Specifier,
    Other,
}

fn shape(tag: Tag) -> Shape {
    if matches!(tag, Tag::ImportClause) {
        return Shape::Clause;
    }
    if matches!(tag, Tag::ImportDeclaration) {
        return Shape::Import;
    }
    if matches!(tag, Tag::ImportEqualsDeclaration) {
        return Shape::Alias;
    }
    if matches!(tag, Tag::ExportDeclaration) {
        return Shape::Export;
    }
    if matches!(tag, Tag::ExportSpecifier) {
        return Shape::Specifier;
    }
    Shape::Other
}

fn named_imports(tag: Tag) -> bool {
    matches!(tag, Tag::NamedImports)
}

fn type_specifier(tag: Tag) -> bool {
    matches!(tag, Tag::ImportSpecifier | Tag::ExportSpecifier)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn marked(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    type_specifier(tag) && flag(file, node, 0)
}

fn first_typed(file: &SourceFile, list: Handle, slot: usize) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, list, slot, i) {
        if let Some(info) = header(file, entry)
            && marked(file, entry, info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn typed(file: &SourceFile, list: Handle) -> Option<Span> {
    if let Some(slot) = locate(file, list, 47) {
        return first_typed(file, list, slot);
    }
    None
}

enum Phase {
    Deferred,
    Typed,
    Ordinary,
}

fn defer_word(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwDefer)
}

fn type_word(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwType)
}

fn phase(file: &SourceFile, node: Handle) -> Phase {
    if let Some(entry) = field(file, node, 1)
        && let Value::Token(Some(kind)) = entry.value
    {
        if defer_word(kind) {
            return Phase::Deferred;
        }
        if type_word(kind) {
            return Phase::Typed;
        }
    }
    Phase::Ordinary
}

fn deferred(file: &SourceFile, node: Handle, span: Span) -> Option<Issue> {
    if has(file, node, 4) {
        return Some(marks::emit_defer_default(span));
    }
    if let Some(names) = read(file, node, 49)
        && named_imports(names.tag)
    {
        return Some(marks::emit_defer_named(span));
    }
    None
}

fn types(src: &[u8], file: &SourceFile, node: Handle, span: Span) -> Option<Issue> {
    if let Some(names) = first(file, node, 49) {
        if has(file, node, 4) {
            return Some(marks::emit_type_default(span));
        }
        if let Some(bad) = typed(file, names)
            && let Some(token) = token_at(src, file, bad.start)
        {
            return Some(marks::emit_type_import(token));
        }
    }
    None
}

fn clause(src: &[u8], file: &SourceFile, node: Handle, span: Span) -> Option<Issue> {
    match phase(file, node) {
        Phase::Deferred => deferred(file, node, span),
        Phase::Typed => types(src, file, node, span),
        Phase::Ordinary => None,
    }
}

fn alias(file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if let Some(span) = declared(file, node, 0) {
        return Some(marks::emit_declare(span));
    }
    if flag(file, node, 2) && specifier(file, node, info.tag).is_none() {
        return Some(marks::emit_type_alias(info.span));
    }
    None
}

fn exported(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if flag(file, node, 1)
        && let Some(names) = first(file, node, 55)
        && let Some(bad) = typed(file, names)
        && let Some(token) = token_at(src, file, bad.start)
    {
        return Some(marks::emit_type_export(token));
    }
    None
}

fn quoted(file: &SourceFile, node: Handle, path: &Stack) -> Option<Issue> {
    if let Some(owner) = parent(path, 1)
        && !has(file, owner, 51)
        && let Some(key) = read(file, node, 46)
        && text(key.tag)
    {
        return Some(marks::emit_string_export(key.span));
    }
    None
}

pub(crate) fn check_import_clause_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        return match shape(info.tag) {
            Shape::Clause => clause(src, file, node, info.span),
            Shape::Import => {
                if let Some(span) = declared(file, node, 0) {
                    return Some(marks::emit_declare(span));
                }
                None
            }
            Shape::Alias => alias(file, node, &info),
            Shape::Export => exported(src, file, node),
            Shape::Specifier => quoted(file, node, path),
            Shape::Other => None,
        };
    }
    None
}
