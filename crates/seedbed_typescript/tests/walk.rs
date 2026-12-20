#[cfg(test)]
mod tests {
    use seedbed_typescript::Event::{Enter, Leave};
    use seedbed_typescript::NodeKind::{
        BinaryExpression, Identifier, ParenthesizedExpression, SlashToken,
    };
    use seedbed_typescript::{Arena, Event, Node, NodeId, NodeKind, Span, Walk, WalkError};

    fn add(arena: &mut Arena, kind: NodeKind) -> NodeId {
        let span = Span { start: 0, stop: 1 };
        arena.push(Node { span, kind }).ok().unwrap()
    }

    fn expect(walk: &mut Walk, arena: &Arena, expected: Event) {
        let ((Ok(Some(Enter(id))), Enter(want)) | (Ok(Some(Leave(id))), Leave(want))) =
            (walk.next(arena), expected)
        else {
            panic!("unexpected walk event");
        };
        assert!(std::ptr::eq(
            arena.node(id).unwrap(),
            arena.node(want).unwrap()
        ));
    }

    #[test]
    fn walk_resumes_siblings_and_ignores_unreachable_nodes() {
        let mut arena = Arena::empty();
        let x = add(&mut arena, Identifier);
        let inner = add(&mut arena, ParenthesizedExpression { value: x });
        let lhs = add(&mut arena, ParenthesizedExpression { value: inner });
        add(&mut arena, Identifier);
        let op = add(&mut arena, SlashToken);
        let y = add(&mut arena, Identifier);
        let rhs = add(&mut arena, ParenthesizedExpression { value: y });
        let root = add(&mut arena, BinaryExpression { lhs, op, rhs });
        add(&mut arena, ParenthesizedExpression { value: root });
        let mut walk = Walk::from_root(root);
        for event in [
            Enter(root),
            Enter(lhs),
            Enter(inner),
            Enter(x),
            Leave(x),
            Leave(inner),
            Leave(lhs),
            Enter(op),
            Leave(op),
            Enter(rhs),
            Enter(y),
            Leave(y),
            Leave(rhs),
            Leave(root),
        ] {
            expect(&mut walk, &arena, event);
        }
        for _ in 0..2 {
            assert!(matches!(walk.next(&arena), Ok(None)));
        }
    }

    #[test]
    fn deep_chain_enters_and_leaves_every_node() {
        let mut arena = Arena::empty();
        let mut root = add(&mut arena, Identifier);
        let mut ids = vec![root];
        for _ in 0..50_000 {
            root = add(&mut arena, ParenthesizedExpression { value: root });
            ids.push(root);
        }
        let mut walk = Walk::from_root(root);
        for &id in ids.iter().rev() {
            expect(&mut walk, &arena, Enter(id));
        }
        for id in ids {
            expect(&mut walk, &arena, Leave(id));
        }
        assert!(matches!(walk.next(&arena), Ok(None)));
    }

    #[test]
    fn missing_root_is_an_error() {
        let root = add(&mut Arena::empty(), Identifier);
        let mut walk = Walk::from_root(root);
        assert!(matches!(
            walk.next(&Arena::empty()),
            Err(WalkError::InvalidNode)
        ));
    }
}
