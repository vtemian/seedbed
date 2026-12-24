use super::super::{Access, FunctionFields, ObjectBody, ObjectField};
use super::{
    Field, Handle, Header, Items, Kind, Node, NodeId, Parser, Role, Span, Tag, Value, context,
    direct, handle, many, one, ordinary, parameter,
};

mod call;
mod function;
mod object;

fn info(n: &Node, tag: Tag) -> Header {
    Header {
        tag,
        span: n.span,
        flags: context(n.context),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn leaf(n: &Node, tag: Tag, span: Option<Span>, inner: bool) -> Option<Header> {
    let Some(s) = span else {
        return None;
    };
    let mut flags = context(n.context);
    if inner {
        flags.decorator = false;
    }
    Some(Header {
        tag,
        span: s,
        flags,
    })
}

pub(super) fn virtual_header(n: &Node, part: usize) -> Option<Header> {
    match (&n.kind, part) {
        (Kind::ThisParameter { name_stop, .. }, 0) => Some(Header {
            tag: Tag::Identifier,
            span: Span {
                start: n.span.start,
                stop: *name_stop,
            },
            flags: context(n.context),
        }),
        (Kind::MissingTypeReference | Kind::JsDocFunctionReference, 0) => {
            Some(info(n, Tag::Identifier))
        }
        (Kind::FunctionExpression(_, span, _, _), 2) => leaf(n, Tag::AsyncKeyword, *span, true),
        (Kind::FunctionExpression(_, _, f, _), 3) => leaf(n, Tag::AsteriskToken, f.star, true),
        (Kind::FunctionDeclaration(f, _), 3) => leaf(n, Tag::AsteriskToken, f.star, false),
        (Kind::MethodDeclaration(_, star, _, _), 3) => leaf(n, Tag::AsteriskToken, *star, false),
        (
            Kind::MethodDeclaration(_, _, f, _)
            | Kind::PropertyAssignment(_, f, _)
            | Kind::ShorthandPropertyAssignment(_, f, _, _),
            4,
        ) => leaf(n, Tag::QuestionToken, f.question, false),
        (Kind::PropertyDeclaration { question, .. }, 4) => {
            leaf(n, Tag::QuestionToken, *question, false)
        }
        (
            Kind::MethodDeclaration(_, _, f, _)
            | Kind::PropertyAssignment(_, f, _)
            | Kind::ShorthandPropertyAssignment(_, f, _, _),
            5,
        ) => leaf(n, Tag::ExclamationToken, f.bang, false),
        (Kind::ShorthandPropertyAssignment(_, _, equal, _), 6) => {
            leaf(n, Tag::EqualsToken, *equal, false)
        }
        (Kind::ForOfStatement(span, _, _, _), 7) => leaf(n, Tag::AwaitKeyword, *span, false),
        _ => None,
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
fn direct_header(n: &Node) -> Option<Header> {
    let tag = match &n.kind {
        Kind::ModifiedParameter { .. } | Kind::ThisParameter { .. } => Tag::Parameter,
        Kind::TypeOfImport(_) => Tag::ImportType,
        Kind::CallExpression(..) => Tag::CallExpression,
        Kind::TaggedTemplateExpression(..) => Tag::TaggedTemplateExpression,
        Kind::NewExpression(..) => Tag::NewExpression,
        Kind::MissingTypeReference | Kind::JsDocFunctionReference => Tag::TypeReference,
        Kind::SimpleArrow { .. } | Kind::ParenArrow { .. } => Tag::ArrowFunction,
        Kind::FunctionDeclaration(..) => Tag::FunctionDeclaration,
        Kind::FunctionExpression(..) => Tag::FunctionExpression,
        Kind::ConstructorType { .. } => Tag::ConstructorType,
        Kind::PropertyAssignment(..) => Tag::PropertyAssignment,
        Kind::ShorthandPropertyAssignment(..) => Tag::ShorthandPropertyAssignment,
        Kind::MethodDeclaration(..) => Tag::MethodDeclaration,
        Kind::PropertyDeclaration { .. } => Tag::PropertyDeclaration,
        Kind::ForOfStatement(..) => Tag::ForOfStatement,
        Kind::ValueGetter(..) => Tag::GetAccessor,
        Kind::ValueSetter(..) => Tag::SetAccessor,
        Kind::Constructor(_) => Tag::Constructor,
        Kind::Optional(_, _, access) => return Some(call::header(n, access)),
        _ => return ordinary(n),
    };
    Some(info(n, tag))
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
fn underlying(
    state: &Parser,
    mut id: NodeId,
    span: Span,
    mut disallow: Option<bool>,
) -> Option<Header> {
    loop {
        let Some(n) = state.node(id) else { return None };
        let base = match &n.kind {
            Kind::ModifiedClassMember(_, v)
            | Kind::ModifiedTypeMember(_, v)
            | Kind::ModifiedDeclaration(_, v, _) => *v,
            Kind::LoopDeclarations(v) => {
                if disallow.is_none() {
                    disallow = Some(!n.context.allow_in);
                }
                *v
            }
            _ => {
                let Some(mut h) = direct_header(n) else {
                    return None;
                };
                h.span = span;
                if let Some(flag) = disallow {
                    h.flags.disallow_in = flag;
                }
                return Some(h);
            }
        };
        if base.0 >= id.0 {
            return None;
        }
        id = base;
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub(super) fn arena_header(state: &Parser, id: NodeId, ambient: bool) -> Option<Header> {
    let Some(n) = state.node(id) else { return None };
    let Some(mut h) = underlying(state, id, n.span, None) else {
        return None;
    };
    if ambient {
        h.flags.ambient = true;
    }
    Some(h)
}

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn borrowed(items: &Option<Items>) -> Option<&Items> {
    let Some(xs) = items else { return None };
    Some(xs)
}

fn virtual_child(owner: NodeId, part: usize, span: Option<Span>) -> Option<Handle> {
    if span.is_some() {
        Some(Handle::Virtual { owner, part })
    } else {
        None
    }
}

fn derived<'a>(role: usize) -> Field<'a> {
    Field {
        role: Role(role),
        value: Value::Derived,
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
fn inline_field<'a>(
    state: &'a Parser,
    n: &'a Node,
    owner: NodeId,
    slot: usize,
) -> Option<Field<'a>> {
    match &n.kind {
        Kind::ThisParameter { ty, .. } => parameter(Handle::Virtual { owner, part: 0 }, *ty, slot),
        Kind::MissingTypeReference | Kind::JsDocFunctionReference => match slot {
            0 => Some(one(17, Some(Handle::Virtual { owner, part: 0 }))),
            1 => Some(many(12, None)),
            _ => None,
        },
        Kind::ForOfStatement(aw, init, expr, body) => match slot {
            0 => Some(one(27, virtual_child(owner, 7, *aw))),
            1 => Some(one(7, Some(Handle::Arena(*init)))),
            2 => Some(one(10, Some(Handle::Arena(*expr)))),
            3 => Some(one(28, Some(Handle::Arena(*body)))),
            _ => None,
        },
        Kind::CallExpression(..)
        | Kind::TaggedTemplateExpression(..)
        | Kind::NewExpression(..)
        | Kind::Optional(..) => call::read(state, &n.kind, slot),
        Kind::SimpleArrow { .. }
        | Kind::ParenArrow { .. }
        | Kind::ConstructorType { .. }
        | Kind::FunctionDeclaration(..)
        | Kind::FunctionExpression(..) => function::read(state, &n.kind, owner, slot),
        Kind::PropertyAssignment(..)
        | Kind::ShorthandPropertyAssignment(..)
        | Kind::MethodDeclaration(..)
        | Kind::PropertyDeclaration { .. }
        | Kind::ValueGetter(..)
        | Kind::ValueSetter(..)
        | Kind::Constructor(_) => object::read(&n.kind, owner, slot),
        _ => direct(n, owner, slot),
    }
}

fn styled(list: &Items, ambient: bool) -> Field<'_> {
    if ambient {
        Field {
            role: Role(2),
            value: Value::Ambient(list),
        }
    } else {
        many(2, Some(list))
    }
}

fn class_style(state: &Parser, n: &Node, base: NodeId) -> bool {
    let Some(flags) = n.context.class_member else {
        return false;
    };
    if !flags.declared {
        return false;
    }
    let Some(info) = underlying(state, base, n.span, None) else {
        return false;
    };
    matches!(info.tag, Tag::PropertyDeclaration | Tag::MethodDeclaration)
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
fn owner(state: &Parser, mut id: NodeId, slot: usize) -> Option<NodeId> {
    loop {
        let Some(n) = state.node(id) else { return None };
        let base = match &n.kind {
            Kind::ModifiedParameter { value, .. }
            | Kind::ModifiedTypeMember(_, value)
            | Kind::ModifiedDeclaration(_, value, _)
            | Kind::ModifiedClassMember(_, value) => {
                if slot == 0 {
                    return Some(id);
                }
                *value
            }
            Kind::LoopDeclarations(value) => *value,
            Kind::TypeOfImport(value) => {
                if slot == 4 {
                    return Some(id);
                }
                *value
            }
            _ => return Some(id),
        };
        if base.0 >= id.0 {
            return None;
        }
        id = base;
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
pub(super) fn arena(state: &Parser, id: NodeId, slot: usize) -> Option<Field<'_>> {
    let Some(found) = owner(state, id, slot) else {
        return None;
    };
    let Some(n) = state.node(found) else {
        return None;
    };
    match &n.kind {
        Kind::ModifiedParameter { modifiers, .. } | Kind::ModifiedTypeMember(modifiers, _) => {
            Some(many(2, Some(modifiers)))
        }
        Kind::ModifiedDeclaration(modifiers, _, ambient) => Some(styled(modifiers, *ambient)),
        Kind::ModifiedClassMember(modifiers, value) => {
            Some(styled(modifiers, class_style(state, n, *value)))
        }
        Kind::TypeOfImport(_) => Some(Field {
            role: Role(18),
            value: Value::Flag(true),
        }),
        _ => inline_field(state, n, found, slot),
    }
}
