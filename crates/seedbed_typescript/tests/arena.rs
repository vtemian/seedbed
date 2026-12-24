#[cfg(test)]
mod tests {
    use seedbed_typescript::{Arena, Items, Node, NodeId, NodeKind, Span};

    type List = (usize, usize, Vec<usize>, bool);

    fn push(arena: &mut Arena, start: usize, stop: usize, kind: NodeKind) -> Option<NodeId> {
        let span = Span { start, stop };
        arena.push(Node { span, kind }).ok()
    }

    fn build(end: usize) -> Option<(usize, Option<List>)> {
        let mut arena = Arena::empty();
        let name = push(&mut arena, 0, 3, NodeKind::Identifier)?;
        let mut values = Vec::new();
        if end == 10 {
            values.push(push(&mut arena, 4, 5, NodeKind::Identifier)?);
            values.push(push(&mut arena, 7, 8, NodeKind::Identifier)?);
        }
        let stop = end - 1;
        let arguments = (end > 3).then_some(Items {
            span: Span { start: 4, stop },
            values,
            trailing_comma: end == 10,
        });
        let kind = NodeKind::TypeReference { name, arguments };
        let parent = push(&mut arena, 0, end, kind)?;
        for i in 10..1024 {
            push(&mut arena, i, i + 1, NodeKind::Identifier)?;
        }
        let NodeKind::TypeReference { name, arguments } = &arena.node(parent)?.kind else {
            return None;
        };
        let list = if let Some(items) = arguments {
            let mut starts = Vec::new();
            for &id in &items.values {
                starts.push(arena.node(id)?.span.start);
            }
            let span = items.span;
            Some((span.start, span.stop, starts, items.trailing_comma))
        } else {
            None
        };
        Some((arena.node(*name)?.span.stop, list))
    }

    #[test]
    fn optional_children_keep_their_order_and_spans_after_growth() {
        assert_eq!(build(3), Some((3, None)));
        assert_eq!(build(5), Some((3, Some((4, 4, vec![], false)))));
        assert_eq!(build(10), Some((3, Some((4, 9, vec![4, 7], true)))));
    }

    #[test]
    fn out_of_bounds_ids_return_none() {
        let mut arena = Arena::empty();
        let id = push(&mut arena, 0, 1, NodeKind::Identifier).unwrap();
        assert!(Arena::empty().node(id).is_none());
    }
}
