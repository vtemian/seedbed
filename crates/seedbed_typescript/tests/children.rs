#[cfg(test)]
mod tests {
    use seedbed_typescript::{
        Arena, Children, Mode, Node, NodeId, NodeKind, Span, Tree, WalkError, parse,
    };

    fn children<const N: usize>(
        tree: &Tree,
        src: &str,
        parent: NodeId,
        expected: [&str; N],
    ) -> [NodeId; N] {
        let mut cursor = Children::of(parent);
        let ids = expected.map(|text| {
            let Ok(Some(id)) = cursor.next(&tree.arena) else {
                panic!("expected child {text}");
            };
            let span = tree.arena.node(id).unwrap().span;
            assert_eq!(&src[span.start..span.stop], text);
            id
        });
        for _ in 0..2 {
            assert!(matches!(cursor.next(&tree.arena), Ok(None)));
        }
        ids
    }

    #[test]
    fn file_and_arrow_keep_projected_field_order() {
        let src = "const f = <T,>(x: T) => x; if (ok) f<A,B>(y);";
        let tree = parse(src.as_bytes(), Mode::Tsx).ok().unwrap();
        let visit = |id, text| children(&tree, src, id, [text])[0];
        let [first, second, eof] = children(
            &tree,
            src,
            tree.root,
            ["const f = <T,>(x: T) => x;", "if (ok) f<A,B>(y);", ""],
        );
        children(&tree, src, eof, []);
        let list = visit(first, "const f = <T,>(x: T) => x");
        let decl = visit(list, "f = <T,>(x: T) => x");
        let [_, arrow] = children(&tree, src, decl, ["f", "<T,>(x: T) => x"]);
        let [ty, param, _, _] = children(&tree, src, arrow, ["T", "x: T", "=>", "x"]);
        visit(ty, "T");
        children(&tree, src, param, ["x", "T"]);
        let [_, yes] = children(&tree, src, second, ["ok", "f<A,B>(y);"]);
        let call = visit(yes, "f<A,B>(y)");
        children(&tree, src, call, ["f", "A", "B", "y"]);
    }

    #[test]
    fn jsx_keeps_attributes_in_order_without_type_arguments() {
        let src = "<A p={1} q={f()}/>;";
        let tree = parse(src.as_bytes(), Mode::Tsx).ok().unwrap();
        let [stmt, _] = children(&tree, src, tree.root, [src, ""]);
        let [tag] = children(&tree, src, stmt, ["<A p={1} q={f()}/>"]);
        let [_, attrs] = children(&tree, src, tag, ["A", "p={1} q={f()}"]);
        let [_, q] = children(&tree, src, attrs, ["p={1}", "q={f()}"]);
        let [_, value] = children(&tree, src, q, ["q", "{f()}"]);
        let [call] = children(&tree, src, value, ["f()"]);
        children(&tree, src, call, ["f"]);
    }

    fn add(arena: &mut Arena, kind: NodeKind) -> NodeId {
        let span = Span { start: 0, stop: 1 };
        arena.push(Node { span, kind }).ok().unwrap()
    }

    #[test]
    fn missing_parents_self_references_and_forward_edges_are_rejected() {
        let mut other = Arena::empty();
        let zero = add(&mut other, NodeKind::Identifier);
        let one = add(&mut other, NodeKind::Identifier);
        assert!(matches!(
            Children::of(zero).next(&Arena::empty()),
            Err(WalkError::InvalidNode)
        ));
        for value in [zero, one] {
            let mut arena = Arena::empty();
            let parent = add(&mut arena, NodeKind::ExpressionStatement { value });
            add(&mut arena, NodeKind::Identifier);
            assert!(matches!(
                Children::of(parent).next(&arena),
                Err(WalkError::InvalidChild)
            ));
        }
    }
}
