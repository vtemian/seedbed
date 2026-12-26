use super::jump::callable;
use super::modifiers::{self, Seen};
use super::name_chain::{Mode, valid};
use super::operand::{self, token_at};
use super::reference::iteration;
use super::signatures::{has, parent};
use super::site::token;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{first, locate, read};
use crate::parser::full::{DeclarationKind, SourceFile};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

fn source_file(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile)
}

fn declaration(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ClassDeclaration
            | Tag::FunctionDeclaration
            | Tag::EnumDeclaration
            | Tag::ModuleDeclaration
            | Tag::VariableStatement
    )
}

fn bare(seen: &Seen) -> bool {
    !(seen.declare || seen.export || seen.default)
}

fn needs(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    declaration(tag) && bare(&modifiers::collect(file, node))
}

fn undeclared(file: &SourceFile, root: Handle) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, root, 0, i) {
        if let Some(info) = header(file, entry)
            && needs(file, entry, info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn root(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if file.kind().ambient()
        && let Some(span) = undeclared(file, node)
        && let Some(start) = token_at(src, file, span.start)
    {
        return Some(marks::emit_declare(start));
    }
    None
}

fn module_block(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleBlock)
}

fn block(tag: Tag) -> bool {
    matches!(tag, Tag::Block)
}

fn declare(tag: Tag) -> bool {
    matches!(tag, Tag::DeclareKeyword)
}

pub(super) fn declared(file: &SourceFile, node: Handle, slot: usize) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, node, slot, i) {
        if let Some(info) = header(file, entry)
            && declare(info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn redundant(file: &SourceFile, node: Handle, outer: &Header) -> Option<Span> {
    if module_block(outer.tag)
        && outer.flags.ambient
        && let Some(slot) = locate(file, node, 2)
    {
        return declared(file, node, slot);
    }
    None
}

fn executable(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Block
            | Tag::EmptyStatement
            | Tag::ExpressionStatement
            | Tag::DebuggerStatement
            | Tag::IfStatement
            | Tag::DoStatement
            | Tag::WhileStatement
            | Tag::ForStatement
            | Tag::ForInStatement
            | Tag::ForOfStatement
            | Tag::ContinueStatement
            | Tag::BreakStatement
            | Tag::ReturnStatement
            | Tag::WithStatement
            | Tag::SwitchStatement
            | Tag::LabeledStatement
            | Tag::ThrowStatement
            | Tag::TryStatement
    )
}

fn container(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile | Tag::ModuleBlock | Tag::Block)
}

fn first_executable(file: &SourceFile, owner: Handle) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, owner, 0, i) {
        if let Some(info) = header(file, entry)
            && executable(info.tag)
        {
            return Some(info.span);
        }
        i += 1;
    }
    None
}

fn same(a: Span, b: Span) -> bool {
    a.start == b.start && a.stop == b.stop
}

fn statement(src: &[u8], file: &SourceFile, owner: Handle, span: Span) -> Option<Issue> {
    if let Some(earliest) = first_executable(file, owner)
        && same(earliest, span)
        && let Some(start) = token_at(src, file, span.start)
    {
        return Some(marks::emit_statement(start));
    }
    None
}

fn number(tag: Tag) -> bool {
    matches!(tag, Tag::NumericLiteral | Tag::BigIntLiteral)
}

fn numeric(tag: Tag) -> bool {
    matches!(tag, Tag::NumericLiteral)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral | Tag::NoSubstitutionTemplateLiteral)
}

fn truth(tag: Tag) -> bool {
    matches!(tag, Tag::TrueKeyword | Tag::FalseKeyword)
}

fn prefix(tag: Tag) -> bool {
    matches!(tag, Tag::PrefixUnaryExpression)
}

fn minus(kind: Option<TokenKind>) -> bool {
    matches!(kind, Some(TokenKind::Minus))
}

fn magnitude(file: &SourceFile, node: Handle, tag: Tag) -> Option<Tag> {
    if prefix(tag) {
        if minus(token(file, node))
            && let Some(operand) = read(file, node, 107)
        {
            return Some(operand.tag);
        }
        return None;
    }
    Some(tag)
}

fn literal(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if let Some(base) = magnitude(file, node, tag)
        && number(base)
    {
        return true;
    }
    truth(tag) || text(tag)
}

fn property_access(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyAccessExpression)
}

fn element_access(tag: Tag) -> bool {
    matches!(tag, Tag::ElementAccessExpression)
}

fn index(file: &SourceFile, node: Handle) -> bool {
    if let Some(argument) = first(file, node, 16)
        && let Some(info) = header(file, argument)
    {
        if text(info.tag) {
            return true;
        }
        if let Some(base) = magnitude(file, argument, info.tag) {
            return numeric(base);
        }
    }
    false
}

fn member(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    if let Some(base) = first(file, node, 10)
        && valid(file, base, Mode::Entity)
    {
        return property_access(tag) || (element_access(tag) && index(file, node));
    }
    false
}

fn variable(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclaration)
}

fn property(tag: Tag) -> bool {
    matches!(tag, Tag::PropertyDeclaration)
}

fn constant(info: &Header) -> bool {
    matches!(info.flags.declaration, Some(DeclarationKind::Const))
}

fn reported(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    init: Handle,
    fixed: bool,
) -> Option<Issue> {
    if let Some(value) = header(file, init) {
        let inferred = fixed && !has(file, node, 6);
        if inferred && (literal(file, init, value.tag) || member(file, init, value.tag)) {
            return None;
        }
        if let Some(span) = operand::span(src, file, init) {
            if inferred {
                return Some(marks::emit_constant(span));
            }
            return Some(marks::emit_initializer(span));
        }
    }
    None
}

fn initial(src: &[u8], file: &SourceFile, node: Handle, tag: Tag, path: &Stack) -> Option<Issue> {
    if (variable(tag) || property(tag))
        && let Some(init) = first(file, node, 7)
        && let Some(owner) = parent(path, 0)
        && let Some(outer) = header(file, owner)
        && let Some(above) = parent(path, 1)
        && let Some(holder) = header(file, above)
        && !(variable(tag) && iteration(holder.tag))
    {
        let fixed = modifiers::collect(file, node).readonly || constant(&outer);
        return reported(src, file, node, init, fixed);
    }
    None
}

fn assignment(tag: Tag) -> bool {
    matches!(tag, Tag::ExportAssignment)
}

fn exported(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(value) = first(file, node, 10)
        && !valid(file, value, Mode::Entity)
        && let Some(span) = operand::span(src, file, value)
    {
        return Some(marks::emit_assignment(span));
    }
    None
}

struct Place<'a> {
    owner: Handle,
    outer: Tag,
    role: usize,
    path: &'a Stack,
}

fn body(place: &Place<'_>, tag: Tag) -> bool {
    block(tag) && callable(place.outer) && place.role == 21
}

fn listed(place: &Place<'_>, tag: Tag) -> bool {
    place.role == 0 && executable(tag) && container(place.outer)
}

fn placed(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    place: &Place<'_>,
) -> Option<Issue> {
    if body(place, info.tag) {
        if let Some(start) = token_at(src, file, info.span.start) {
            return Some(marks::emit_implementation(start));
        }
        return None;
    }
    if listed(place, info.tag) {
        return statement(src, file, place.owner, info.span);
    }
    if assignment(info.tag) {
        return exported(src, file, node);
    }
    initial(src, file, node, info.tag, place.path)
}

fn inside(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    if let Some(frame) = path.ancestor(0)
        && let Some(outer) = header(file, frame.parent)
    {
        if let Some(span) = redundant(file, node, &outer) {
            return Some(marks::emit_redundant(span));
        }
        let place = Place {
            owner: frame.parent,
            outer: outer.tag,
            role: frame.role.0,
            path,
        };
        return placed(src, file, node, info, &place);
    }
    None
}

pub(crate) fn check_ambient_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if source_file(info.tag) {
            return root(src, file, node);
        }
        if info.flags.ambient {
            return inside(src, file, node, &info, path);
        }
    }
    None
}
