use super::accessor_check::class_like;
use super::name_chain::{Mode, valid};
use super::signatures::{has, parent};
use super::site::token;
use super::type_context::mapped_name;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::{first, read};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

enum Usage {
    Member,
    Property,
    Method,
    Other,
}

fn usage(tag: Tag) -> Usage {
    if matches!(tag, Tag::EnumMember) {
        return Usage::Member;
    }
    if matches!(tag, Tag::PropertyDeclaration | Tag::PropertySignature) {
        return Usage::Property;
    }
    if matches!(tag, Tag::MethodDeclaration | Tag::MethodSignature) {
        return Usage::Method;
    }
    Usage::Other
}

fn computed(tag: Tag) -> bool {
    matches!(tag, Tag::ComputedPropertyName)
}

fn literal(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::StringLiteral | Tag::NoSubstitutionTemplateLiteral | Tag::NumericLiteral
    )
}

fn prefix(tag: Tag) -> bool {
    matches!(tag, Tag::PrefixUnaryExpression)
}

fn sign(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::Plus | TokenKind::Minus))
}

fn number(tag: Tag) -> bool {
    matches!(tag, Tag::NumericLiteral)
}

pub(super) fn signed(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if prefix(tag)
        && sign(token(file, node))
        && let Some(operand) = read(file, node, 107)
    {
        return number(operand.tag);
    }
    false
}

fn nameable(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    literal(tag) || signed(file, node, tag) || valid(file, node, Mode::Entity)
}

fn interface(tag: Tag) -> bool {
    matches!(tag, Tag::InterfaceDeclaration)
}

fn type_literal(tag: Tag) -> bool {
    matches!(tag, Tag::TypeLiteral)
}

struct Key {
    node: Handle,
    expr: Handle,
    tag: Tag,
    span: Span,
}

fn key(file: &SourceFile, node: Handle) -> Option<Key> {
    if let Some(name) = first(file, node, 4)
        && let Some(info) = header(file, name)
        && computed(info.tag)
        && let Some(expr) = first(file, name, 10)
        && let Some(value) = header(file, expr)
    {
        return Some(Key {
            node: name,
            expr,
            tag: value.tag,
            span: info.span,
        });
    }
    None
}

fn outside(file: &SourceFile, path: &Stack) -> Option<Tag> {
    if let Some(owner) = parent(path, 0)
        && let Some(info) = header(file, owner)
    {
        return Some(info.tag);
    }
    None
}

fn property(owner: Tag, span: Span) -> Option<Issue> {
    if interface(owner) {
        return Some(marks::emit_interface_member(span));
    }
    if type_literal(owner) {
        return Some(marks::emit_type_member(span));
    }
    if class_like(owner) {
        return Some(marks::emit_class_field(span));
    }
    None
}

fn method(file: &SourceFile, node: Handle, ambient: bool, owner: Tag, span: Span) -> Option<Issue> {
    if interface(owner) {
        return Some(marks::emit_interface_member(span));
    }
    if type_literal(owner) {
        return Some(marks::emit_type_member(span));
    }
    if !class_like(owner) {
        return None;
    }
    if ambient {
        return Some(marks::emit_ambient_method(span));
    }
    if has(file, node, 21) {
        return None;
    }
    Some(marks::emit_overload(span))
}

fn property_name(file: &SourceFile, path: &Stack, name: &Key) -> Option<Issue> {
    if nameable(file, name.expr, name.tag) || mapped_name(file, name.node) {
        return None;
    }
    if let Some(owner) = outside(file, path) {
        return property(owner, name.span);
    }
    None
}

fn method_name(
    file: &SourceFile,
    node: Handle,
    ambient: bool,
    path: &Stack,
    name: &Key,
) -> Option<Issue> {
    if nameable(file, name.expr, name.tag) {
        return None;
    }
    if let Some(owner) = outside(file, path) {
        return method(file, node, ambient, owner, name.span);
    }
    None
}

fn enum_name(name: &Key) -> Option<Issue> {
    if literal(name.tag) {
        return None;
    }
    Some(marks::emit_enum_member(name.span))
}

fn named(file: &SourceFile, node: Handle, info: &Header, path: &Stack) -> Option<Issue> {
    if let Some(name) = key(file, node) {
        return match usage(info.tag) {
            Usage::Member => enum_name(&name),
            Usage::Property => property_name(file, path, &name),
            Usage::Method => method_name(file, node, info.flags.ambient, path, &name),
            Usage::Other => None,
        };
    }
    None
}

fn owner(tag: Tag) -> bool {
    !matches!(usage(tag), Usage::Other)
}

pub(crate) fn check_dynamic_name(
    _src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && owner(info.tag)
    {
        return named(file, node, &info, path);
    }
    None
}
