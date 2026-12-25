use super::accessor_check::abstract_member;
use super::dynamic_name::signed;
use super::operand::{self, token_at};
use super::private_check::inside_class;
use super::signatures::{has, parent};
use super::site::token;
use super::variable_context::single;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header, items};
use crate::parser::full::roles::{first, read};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

pub(super) mod marks;

enum Form {
    Import,
    Assignment,
    Accessor,
    Type,
    Arrow,
    If,
    Catch,
    Class,
    Assertion,
    Property,
    Method,
    Other,
}

fn expression_form(tag: Tag) -> Form {
    if matches!(tag, Tag::ArrowFunction) {
        return Form::Arrow;
    }
    if matches!(tag, Tag::AsExpression | Tag::TypeAssertionExpression) {
        return Form::Assertion;
    }
    if matches!(tag, Tag::IfStatement) {
        return Form::If;
    }
    if matches!(tag, Tag::CatchClause) {
        return Form::Catch;
    }
    Form::Other
}

fn form(tag: Tag) -> Form {
    if matches!(tag, Tag::ImportDeclaration) {
        return Form::Import;
    }
    if matches!(tag, Tag::ExportAssignment) {
        return Form::Assignment;
    }
    if matches!(tag, Tag::GetAccessor | Tag::SetAccessor) {
        return Form::Accessor;
    }
    if matches!(tag, Tag::InterfaceDeclaration | Tag::TypeAliasDeclaration) {
        return Form::Type;
    }
    if matches!(tag, Tag::ClassDeclaration) {
        return Form::Class;
    }
    if matches!(tag, Tag::PropertySignature) {
        return Form::Property;
    }
    if matches!(tag, Tag::MethodSignature) {
        return Form::Method;
    }
    expression_form(tag)
}

fn export(tag: Tag) -> bool {
    matches!(tag, Tag::ExportKeyword)
}

fn declare(tag: Tag) -> bool {
    matches!(tag, Tag::DeclareKeyword)
}

fn modifier(file: &SourceFile, node: Handle, i: usize) -> Option<Header> {
    if let Some(entry) = child(file, node, 0, i) {
        return header(file, entry);
    }
    None
}

fn imported(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(word) = modifier(file, node, 0)
        && export(word.tag)
        && modifier(file, node, 1).is_none()
    {
        return Some(marks::emit_import_modifier(word.span));
    }
    None
}

fn assignable(first: Tag, second: Option<Header>) -> bool {
    match second {
        None => export(first) || declare(first),
        Some(next) => export(first) && declare(next.tag),
    }
}

fn assigned(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(word) = modifier(file, node, 0)
        && modifier(file, node, 2).is_none()
        && assignable(word.tag, modifier(file, node, 1))
    {
        return Some(marks::emit_assignment_modifier(word.span));
    }
    None
}

fn decorator(tag: Tag) -> bool {
    matches!(tag, Tag::Decorator)
}

fn keyword(file: &SourceFile, node: Handle) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, node, 0, i) {
        if let Some(info) = header(file, entry)
            && !decorator(info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn object(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectLiteralExpression)
}

fn type_members(tag: Tag) -> bool {
    matches!(tag, Tag::InterfaceDeclaration | Tag::TypeLiteral)
}

fn accessor(file: &SourceFile, node: Handle, path: &Stack) -> Option<Issue> {
    if let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
    {
        if object(outer.tag) {
            if let Some(span) = keyword(file, node) {
                return Some(marks::emit_object_accessor(span));
            }
            return None;
        }
        if type_members(outer.tag)
            && !abstract_member(file, node)
            && let Some(body) = read(file, node, 21)
        {
            return Some(marks::emit_type_accessor(body.span));
        }
    }
    None
}

fn type_declaration(file: &SourceFile, node: Handle, path: &Stack) -> Option<Issue> {
    if single(file, path)
        && let Some(name) = read(file, node, 4)
    {
        return Some(marks::emit_unblocked_type(name.span));
    }
    None
}

fn next(src: &[u8], file: &SourceFile, pos: usize) -> Option<Token> {
    if let Ok(item) = scan(src, pos, Goal::Normal, file.kind().mode()) {
        return Some(item);
    }
    None
}

fn closes(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::RightParen)
}

fn broken(src: &[u8], file: &SourceFile, pos: usize) -> bool {
    if let Some(item) = next(src, file, pos) {
        if !closes(item.kind) {
            return item.preceding_line_break();
        }
        if let Some(arrow) = next(src, file, item.span.stop) {
            return arrow.preceding_line_break();
        }
    }
    false
}

fn head(file: &SourceFile, node: Handle) -> Option<usize> {
    if let Some(result) = read(file, node, 6) {
        return Some(result.span.stop);
    }
    if let Some(list) = items(file, node, 2) {
        return Some(list.span.stop);
    }
    None
}

fn arrow(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(pos) = head(file, node)
        && broken(src, file, pos)
        && let Some(mark) = read(file, node, 22)
    {
        return Some(marks::emit_arrow_line_break(mark.span));
    }
    None
}

fn empty(tag: Tag) -> bool {
    matches!(tag, Tag::EmptyStatement)
}

fn branch(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(body) = read(file, node, 32)
        && empty(body.tag)
    {
        return Some(marks::emit_empty_branch(body.span));
    }
    None
}

fn caught(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(name) = first(file, node, 43)
        && !has(file, name, 6)
        && let Some(init) = read(file, name, 7)
        && let Some(mark) = token_at(src, file, init.span.start)
    {
        return Some(marks::emit_catch_initializer(mark));
    }
    None
}

fn default_word(tag: Tag) -> bool {
    matches!(tag, Tag::DefaultKeyword)
}

fn exported(file: &SourceFile, node: Handle) -> bool {
    let mut i = 0;
    while let Some(entry) = child(file, node, 0, i) {
        if let Some(info) = header(file, entry)
            && default_word(info.tag)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn class(src: &[u8], file: &SourceFile, node: Handle, span: Span) -> Option<Issue> {
    if !has(file, node, 4)
        && !exported(file, node)
        && let Some(mark) = token_at(src, file, span.start)
    {
        return Some(marks::emit_unnamed_class(mark));
    }
    None
}

fn grouped(tag: Tag) -> bool {
    matches!(tag, Tag::ParenthesizedExpression)
}

fn constant(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::StringLiteral
            | Tag::NoSubstitutionTemplateLiteral
            | Tag::NumericLiteral
            | Tag::BigIntLiteral
            | Tag::TrueKeyword
            | Tag::FalseKeyword
            | Tag::ArrayLiteralExpression
            | Tag::ObjectLiteralExpression
            | Tag::TemplateExpression
            | Tag::PropertyAccessExpression
            | Tag::ElementAccessExpression
    )
}

fn prefix(tag: Tag) -> bool {
    matches!(tag, Tag::PrefixUnaryExpression)
}

fn minus(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::Minus))
}

fn bigint(tag: Tag) -> bool {
    matches!(tag, Tag::BigIntLiteral)
}

fn negated(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if prefix(tag)
        && minus(token(file, node))
        && let Some(operand) = read(file, node, 107)
    {
        return bigint(operand.tag);
    }
    false
}

fn operand_allowed(file: &SourceFile, mut node: Handle) -> bool {
    while let Some(info) = header(file, node) {
        if !grouped(info.tag) {
            return constant(info.tag)
                || signed(file, node, info.tag)
                || negated(file, node, info.tag);
        }
        let Some(inner) = first(file, node, 10) else {
            return false;
        };
        node = inner;
    }
    false
}

fn reference(tag: Tag) -> bool {
    matches!(tag, Tag::TypeReference)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn constant_type(src: &[u8], file: &SourceFile, node: Handle) -> bool {
    if let Some(info) = header(file, node)
        && reference(info.tag)
        && !has(file, node, 12)
        && let Some(name) = read(file, node, 17)
        && identifier(name.tag)
    {
        return spells(src, name.span, Spelling::Scalar, b"const");
    }
    false
}

fn assertion(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(target) = first(file, node, 6)
        && constant_type(src, file, target)
        && let Some(expr) = first(file, node, 10)
        && !operand_allowed(file, expr)
        && let Some(span) = operand::span(src, file, expr)
    {
        return Some(marks::emit_const_assertion(span));
    }
    None
}

fn private(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

fn property(file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(name) = read(file, node, 4)
        && private(name.tag)
    {
        return Some(marks::emit_private_property(name.span));
    }
    None
}

fn method(file: &SourceFile, node: Handle, path: &Stack, span: Span) -> Option<Issue> {
    if let Some(name) = read(file, node, 4)
        && private(name.tag)
        && !inside_class(file, path)
    {
        return Some(marks::emit_private_method(span));
    }
    None
}

pub(crate) fn check_form_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        return match form(info.tag) {
            Form::Import => imported(file, node),
            Form::Assignment => assigned(file, node),
            Form::Accessor => accessor(file, node, path),
            Form::Type => type_declaration(file, node, path),
            Form::Arrow => arrow(src, file, node),
            Form::If => branch(file, node),
            Form::Catch => caught(src, file, node),
            Form::Class => class(src, file, node, info.span),
            Form::Assertion => assertion(src, file, node),
            Form::Property => property(file, node),
            Form::Method => method(file, node, path, info.span),
            Form::Other => None,
        };
    }
    None
}
