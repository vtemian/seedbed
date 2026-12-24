use super::{Field, FunctionFields, Handle, Kind, NodeId, Parser, Role, Span, Value};
use super::{borrowed, derived, handle, many, one, virtual_child};

fn singleton<'a>(role: usize, start: usize, stop: usize, value: Handle) -> Field<'a> {
    Field {
        role: Role(role),
        value: Value::Singleton(Span { start, stop }, value),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn arrow_list(state: &Parser, role: usize, start: usize, id: Option<NodeId>) -> Option<Field<'_>> {
    let Some(i) = id else {
        return Some(many(role, None));
    };
    let Some(n) = state.node(i) else { return None };
    Some(singleton(role, start, n.span.stop, Handle::Arena(i)))
}

fn modifiers<'a>(owner: NodeId, pos: usize, keyword: Option<Span>) -> Field<'a> {
    match keyword {
        Some(kw) => singleton(2, pos, kw.stop, Handle::Virtual { owner, part: 2 }),
        None => many(2, None),
    }
}

fn middle(f: &FunctionFields, owner: NodeId, slot: usize) -> Option<Field<'_>> {
    match slot {
        1 => Some(one(23, virtual_child(owner, 3, f.star))),
        2 => Some(one(4, handle(f.name))),
        3 => Some(many(19, borrowed(&f.types))),
        4 => Some(many(20, Some(&f.parameters))),
        5 => Some(one(6, handle(f.result))),
        _ => None,
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
pub(super) fn read<'a>(
    state: &'a Parser,
    kind: &'a Kind,
    owner: NodeId,
    slot: usize,
) -> Option<Field<'a>> {
    match kind {
        Kind::SimpleArrow {
            pos,
            modifier,
            parameter_start,
            parameter,
            marker,
            body,
        } => match slot {
            0 => arrow_list(state, 2, *pos, *modifier),
            1 => Some(many(19, None)),
            2 => arrow_list(state, 20, *parameter_start, Some(*parameter)),
            3 => Some(one(6, None)),
            4 => Some(one(22, Some(Handle::Arena(*marker)))),
            5 => Some(one(21, Some(Handle::Arena(*body)))),
            6 => Some(derived(12)),
            _ => None,
        },
        Kind::ParenArrow {
            pos,
            modifier,
            type_parameters,
            parameters,
            result,
            marker,
            body,
        } => match slot {
            0 => arrow_list(state, 2, *pos, *modifier),
            1 => Some(many(19, borrowed(type_parameters))),
            2 => Some(many(20, Some(parameters))),
            3 => Some(one(6, handle(*result))),
            4 => Some(one(22, Some(Handle::Arena(*marker)))),
            5 => Some(one(21, Some(Handle::Arena(*body)))),
            6 => Some(derived(12)),
            _ => None,
        },
        Kind::ConstructorType {
            pos,
            modifier,
            type_parameters,
            parameters,
            result,
        } => match slot {
            0 => arrow_list(state, 2, *pos, *modifier),
            1 => Some(many(19, borrowed(type_parameters))),
            2 => Some(many(20, Some(parameters))),
            3 => Some(one(6, Some(Handle::Arena(*result)))),
            4 => Some(derived(12)),
            _ => None,
        },
        Kind::FunctionDeclaration(fields, body) => match slot {
            0 => Some(many(2, None)),
            6 => Some(one(21, handle(*body))),
            7 => Some(many(12, None)),
            _ => middle(fields, owner, slot),
        },
        Kind::FunctionExpression(pos, modifier, fields, body) => match slot {
            0 => Some(modifiers(owner, *pos, *modifier)),
            6 => Some(one(21, Some(Handle::Arena(*body)))),
            7 => Some(derived(12)),
            _ => middle(fields, owner, slot),
        },
        _ => None,
    }
}
