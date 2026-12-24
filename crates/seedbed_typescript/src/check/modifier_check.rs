use super::modifiers::{self, Seen, Word, add, word};
use super::signatures::parent;
use super::variable_context::waits;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::roles::{locate, read};
use crate::text::Span;

pub(super) mod marks;

fn visible(seen: &Seen, private: bool, span: Span) -> Option<Issue> {
    if seen.public || seen.private || seen.protected {
        return Some(marks::emit_visibility(span));
    }
    if seen.overriding.is_some()
        || seen.in_static.is_some()
        || seen.accessor
        || seen.readonly
        || seen.waits.is_some()
    {
        return Some(marks::emit_order(span));
    }
    if seen.is_abstract {
        if private {
            return Some(marks::emit_conflict(span));
        }
        return Some(marks::emit_order(span));
    }
    None
}

fn after_override(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.overriding.is_some() {
        return Some(marks::emit_duplicate(span));
    }
    if seen.declare {
        return Some(marks::emit_conflict(span));
    }
    if seen.readonly || seen.accessor || seen.waits.is_some() {
        return Some(marks::emit_order(span));
    }
    None
}

fn after_static(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.in_static.is_some() {
        return Some(marks::emit_duplicate(span));
    }
    if seen.readonly || seen.waits.is_some() || seen.accessor {
        return Some(marks::emit_order(span));
    }
    if seen.is_abstract {
        return Some(marks::emit_conflict(span));
    }
    if seen.overriding.is_some() {
        return Some(marks::emit_order(span));
    }
    None
}

fn after_field(repeated: bool, conflict: bool, span: Span) -> Option<Issue> {
    if repeated {
        return Some(marks::emit_duplicate(span));
    }
    if conflict {
        return Some(marks::emit_conflict(span));
    }
    None
}

fn after_export(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.export {
        return Some(marks::emit_duplicate(span));
    }
    if seen.declare || seen.is_abstract || seen.waits.is_some() {
        return Some(marks::emit_order(span));
    }
    None
}

fn after_declare(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.declare {
        return Some(marks::emit_duplicate(span));
    }
    if seen.waits.is_some() || seen.overriding.is_some() {
        return Some(marks::emit_async_ambient(span));
    }
    if seen.accessor {
        return Some(marks::emit_conflict(span));
    }
    None
}

fn after_abstract(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.is_abstract {
        return Some(marks::emit_duplicate(span));
    }
    if seen.in_static.is_some() || seen.private {
        return Some(marks::emit_conflict(span));
    }
    if let Some(prior) = seen.waits {
        return Some(marks::emit_conflict(prior));
    }
    if seen.overriding.is_some() || seen.accessor {
        return Some(marks::emit_order(span));
    }
    None
}

fn after_async(seen: &Seen, span: Span) -> Option<Issue> {
    if seen.waits.is_some() {
        return Some(marks::emit_duplicate(span));
    }
    if seen.declare {
        return Some(marks::emit_async_ambient(span));
    }
    if seen.is_abstract {
        return Some(marks::emit_conflict(span));
    }
    None
}

fn pair(seen: &Seen, kind: Word, span: Span) -> Option<Issue> {
    match kind {
        Word::Public | Word::Protected => visible(seen, false, span),
        Word::Private => visible(seen, true, span),
        Word::Override => after_override(seen, span),
        Word::Static => after_static(seen, span),
        Word::Accessor => after_field(seen.accessor, seen.readonly || seen.declare, span),
        Word::Readonly => after_field(seen.readonly, seen.accessor, span),
        Word::Export => after_export(seen, span),
        Word::Default => {
            if seen.export {
                None
            } else {
                Some(marks::emit_order(span))
            }
        }
        Word::Declare => after_declare(seen, span),
        Word::Abstract => after_abstract(seen, span),
        Word::Async => after_async(seen, span),
        Word::Const | Word::Decorator | Word::Other => None,
    }
}

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "Each field records one fact about the declaration"
)]
struct Owner {
    in_namespace: bool,
    ambient: bool,
    parameter: bool,
    misplaced_abstract: bool,
    private_name: bool,
}

fn named(owner: Owner, kind: Word, span: Span) -> Option<Issue> {
    if !owner.private_name {
        return None;
    }
    match kind {
        Word::Public | Word::Private | Word::Protected => {
            Some(marks::emit_private_visibility(span))
        }
        Word::Declare | Word::Abstract => Some(marks::emit_private_modifier(span)),
        Word::Override
        | Word::Static
        | Word::Accessor
        | Word::Readonly
        | Word::Export
        | Word::Default
        | Word::Async
        | Word::Const
        | Word::Decorator
        | Word::Other => None,
    }
}

fn owned(owner: Owner, kind: Word, span: Span) -> Option<Issue> {
    if matches!(kind, Word::Default) && owner.in_namespace {
        return Some(marks::emit_namespace_default(span));
    }
    if matches!(kind, Word::Async) && owner.ambient {
        return Some(marks::emit_async_ambient(span));
    }
    if owner.parameter
        && matches!(
            kind,
            Word::Static | Word::Export | Word::Declare | Word::Async
        )
    {
        return Some(marks::emit_parameter(span));
    }
    if matches!(kind, Word::Abstract) && owner.misplaced_abstract {
        return Some(marks::emit_abstract_owner(span));
    }
    named(owner, kind, span)
}

fn constructor(tag: Tag) -> bool {
    matches!(tag, Tag::Constructor)
}

fn suspends(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::MethodDeclaration
            | Tag::FunctionDeclaration
            | Tag::FunctionExpression
            | Tag::ArrowFunction
    )
}

fn finish(tag: Tag, seen: &Seen) -> Option<Issue> {
    if constructor(tag) {
        if let Some(span) = seen.in_static {
            return Some(marks::emit_constructor(span));
        }
        if let Some(span) = seen.overriding {
            return Some(marks::emit_constructor(span));
        }
        if let Some(span) = seen.waits {
            return Some(marks::emit_constructor(span));
        }
        return None;
    }
    if !suspends(tag)
        && let Some(span) = seen.waits
    {
        return Some(marks::emit_async_owner(span));
    }
    None
}

fn module_scope(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile | Tag::ModuleBlock)
}

fn awaits(tag: Tag) -> bool {
    matches!(tag, Tag::AwaitKeyword)
}

fn asynchronous(tag: Tag) -> bool {
    matches!(tag, Tag::AsyncKeyword)
}

fn abstract_word(tag: Tag) -> bool {
    matches!(tag, Tag::AbstractKeyword)
}

fn constant(tag: Tag) -> bool {
    matches!(tag, Tag::ConstKeyword)
}

fn waiting(file: &SourceFile, node: Handle, first: Tag) -> bool {
    if awaits(first)
        && let Some(list) = read(file, node, 30)
    {
        return waits(&list);
    }
    false
}

fn never(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ClassStaticBlockDeclaration
            | Tag::PropertyAssignment
            | Tag::ShorthandPropertyAssignment
            | Tag::NamespaceExportDeclaration
    )
}

fn local(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ClassExpression | Tag::InterfaceDeclaration | Tag::TypeAliasDeclaration
    )
}

fn variable(tag: Tag) -> bool {
    matches!(tag, Tag::VariableStatement)
}

fn function(tag: Tag) -> bool {
    matches!(tag, Tag::FunctionDeclaration)
}

fn constructible(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration | Tag::ConstructorType)
}

fn enumeration(tag: Tag) -> bool {
    matches!(tag, Tag::EnumDeclaration)
}

fn forbidden(file: &SourceFile, node: Handle, tag: Tag, first: Tag, nested: bool) -> bool {
    if never(tag) {
        return true;
    }
    if !nested {
        return false;
    }
    if variable(tag) {
        return !waiting(file, node, first);
    }
    local(tag)
        || (function(tag) && !asynchronous(first))
        || (constructible(tag) && !abstract_word(first))
        || (enumeration(tag) && !constant(first))
}

fn scan(file: &SourceFile, node: Handle, slot: usize, tag: Tag, owner: Owner) -> Option<Issue> {
    let mut seen = modifiers::empty();
    let mut i = 0;
    while let Some(entry) = child(file, node, slot, i) {
        let Some(info) = header(file, entry) else {
            break;
        };
        let kind = word(info.tag);
        if let Some(issue) = pair(&seen, kind, info.span) {
            return Some(issue);
        }
        if let Some(issue) = owned(owner, kind, info.span) {
            return Some(issue);
        }
        seen = add(seen, kind, info.span);
        i += 1;
    }
    finish(tag, &seen)
}

fn keyword(tag: Tag) -> bool {
    !matches!(tag, Tag::Decorator)
}

fn first_word(file: &SourceFile, node: Handle, slot: usize) -> Option<Header> {
    let mut i = 0;
    while let Some(entry) = child(file, node, slot, i) {
        if let Some(info) = header(file, entry)
            && keyword(info.tag)
        {
            return Some(info);
        }
        i += 1;
    }
    None
}

fn module(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleDeclaration)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

pub(super) fn ambient_module(file: &SourceFile, node: Handle, info: &Header) -> bool {
    if !module(info.tag) {
        return false;
    }
    if info.flags.global {
        return true;
    }
    if let Some(key) = read(file, node, 4) {
        return text(key.tag);
    }
    false
}

pub(super) fn in_namespace(file: &SourceFile, path: &Stack, distance: usize) -> bool {
    if let Some(owner) = parent(path, distance)
        && let Some(info) = header(file, owner)
        && module(info.tag)
    {
        return !ambient_module(file, owner, &info);
    }
    false
}

fn abstract_member(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::GetAccessor | Tag::SetAccessor | Tag::MethodDeclaration | Tag::PropertyDeclaration
    )
}

fn class(tag: Tag) -> bool {
    matches!(tag, Tag::ClassDeclaration)
}

fn abstract_class(file: &SourceFile, node: Handle, tag: Tag) -> bool {
    class(tag) && modifiers::collect(file, node).is_abstract
}

fn parameter(tag: Tag) -> bool {
    matches!(tag, Tag::Parameter)
}

fn private_identifier(tag: Tag) -> bool {
    matches!(tag, Tag::PrivateIdentifier)
}

fn private_name(file: &SourceFile, node: Handle) -> bool {
    if let Some(key) = read(file, node, 4) {
        return private_identifier(key.tag);
    }
    false
}

fn generic(tag: Tag) -> bool {
    matches!(tag, Tag::TypeParameter)
}

fn inspect(
    file: &SourceFile,
    node: Handle,
    slot: usize,
    info: &Header,
    path: &Stack,
) -> Option<Issue> {
    if let Some(first) = first_word(file, node, slot)
        && let Some(above) = parent(path, 0)
        && let Some(outer) = header(file, above)
    {
        if forbidden(file, node, info.tag, first.tag, !module_scope(outer.tag)) {
            return Some(marks::emit_illegal(first.span));
        }
        let owner = Owner {
            in_namespace: in_namespace(file, path, 1),
            ambient: outer.flags.ambient,
            parameter: parameter(info.tag),
            misplaced_abstract: abstract_member(info.tag)
                && !abstract_class(file, above, outer.tag),
            private_name: private_name(file, node),
        };
        return scan(file, node, slot, info.tag, owner);
    }
    None
}

pub(crate) fn check_modifier_check(
    _src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && !generic(info.tag)
        && let Some(slot) = locate(file, node, 2)
    {
        return inspect(file, node, slot, &info, path);
    }
    None
}
