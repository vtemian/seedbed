use super::{Field, Handle, Kind, NodeId, ObjectBody, ObjectField};
use super::{borrowed, derived, handle, many, one, virtual_child};

fn key(f: &ObjectField, owner: NodeId, slot: usize) -> Option<Field<'_>> {
    match slot {
        1 => Some(one(4, Some(Handle::Arena(f.name)))),
        2 => Some(one(5, virtual_child(owner, 4, f.question))),
        3 => Some(one(24, virtual_child(owner, 5, f.bang))),
        _ => None,
    }
}

fn tail(t: &ObjectBody, slot: usize) -> Option<Field<'_>> {
    match slot {
        0 => Some(many(19, borrowed(&t.types))),
        1 => Some(many(20, Some(&t.parameters))),
        2 => Some(one(6, handle(t.result))),
        3 => Some(one(21, handle(t.body))),
        4 => Some(derived(12)),
        _ => None,
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Only the delegated layout family is handled here"
)]
pub(super) fn read(kind: &Kind, owner: NodeId, slot: usize) -> Option<Field<'_>> {
    match kind {
        Kind::PropertyAssignment(ms, field, init) => match slot {
            0 => Some(many(2, borrowed(ms))),
            4 => Some(one(7, Some(Handle::Arena(*init)))),
            _ => key(field, owner, slot),
        },
        Kind::ShorthandPropertyAssignment(ms, field, equal, init) => match slot {
            0 => Some(many(2, borrowed(ms))),
            4 => Some(one(25, virtual_child(owner, 6, *equal))),
            5 => Some(one(26, handle(*init))),
            _ => key(field, owner, slot),
        },
        Kind::PropertyDeclaration {
            name,
            question,
            bang,
            ty,
            init,
        } => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*name)))),
            2 => Some(one(5, virtual_child(owner, 4, *question))),
            3 => Some(one(24, handle(*bang))),
            4 => Some(one(6, handle(*ty))),
            5 => Some(one(7, handle(*init))),
            _ => None,
        },
        Kind::MethodDeclaration(ms, star, field, body) => match slot {
            0 => Some(many(2, borrowed(ms))),
            1 => Some(one(23, virtual_child(owner, 3, *star))),
            2 => Some(one(4, Some(Handle::Arena(field.name)))),
            3 => Some(one(5, virtual_child(owner, 4, field.question))),
            4 => Some(one(24, virtual_child(owner, 5, field.bang))),
            5 => tail(body, 0),
            6 => tail(body, 1),
            7 => tail(body, 2),
            8 => tail(body, 3),
            9 => tail(body, 4),
            _ => None,
        },
        Kind::ValueGetter(ms, name, body) | Kind::ValueSetter(ms, name, body) => match slot {
            0 => Some(many(2, borrowed(ms))),
            1 => Some(one(4, Some(Handle::Arena(*name)))),
            2 => tail(body, 0),
            3 => tail(body, 1),
            4 => tail(body, 2),
            5 => tail(body, 3),
            6 => tail(body, 4),
            _ => None,
        },
        Kind::Constructor(body) => match slot {
            0 => Some(many(2, None)),
            1 => tail(body, 0),
            2 => tail(body, 1),
            3 => tail(body, 2),
            4 => tail(body, 3),
            5 => tail(body, 4),
            _ => None,
        },
        _ => None,
    }
}
