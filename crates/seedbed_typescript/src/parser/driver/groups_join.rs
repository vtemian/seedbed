use crate::parser::full::Items;

pub(super) fn join(mut left: Items, right: &Items) -> Items {
    left.span.stop = right.span.stop;
    left.trailing_comma = false;
    let mut i = 0;
    while i < right.values.len() {
        left.values.push(right.values[i]);
        i += 1;
    }
    left
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::join;
    use crate::full::{Context, Items, Kind, Node, Parser};
    use crate::{Mode, Span};

    fn group(state: &mut Parser, start: usize, stop: usize) -> Items {
        let mut values = Vec::new();
        for pos in start..stop {
            let node = Node {
                kind: Kind::Identifier,
                context: Context::root(),
                span: Span {
                    start: pos,
                    stop: pos + 1,
                },
            };
            let Ok(item) = state.push(node) else {
                panic!("expected room for the group")
            };
            values.push(item.id);
        }
        Items {
            span: Span { start, stop },
            values,
            trailing_comma: true,
        }
    }

    #[test]
    fn joins_in_source_order_without_consuming_the_second_group() {
        let mut state = Parser::empty(Mode::Ts);
        let left = group(&mut state, 2, 4);
        let right = group(&mut state, 4, 7);
        let joined = join(left, &right);
        assert_eq!((joined.span.start, joined.span.stop), (2, 7));
        assert!(!joined.trailing_comma);
        assert_eq!(joined.values.len(), 5);
        for (i, id) in joined.values.iter().enumerate() {
            assert_eq!(state.node(*id).unwrap().span.start, 2 + i);
        }
        assert_eq!(right.values.len(), 3);
        assert!(right.trailing_comma);
        for (i, id) in right.values.iter().enumerate() {
            assert_eq!(state.node(*id).unwrap().span.start, 4 + i);
        }
    }

    #[test]
    fn empty_groups_preserve_the_outer_boundaries() {
        for (middle, stop) in [(1, 1), (1, 4), (4, 4)] {
            let mut state = Parser::empty(Mode::Tsx);
            let left = group(&mut state, 1, middle);
            let right = group(&mut state, middle, stop);
            let joined = join(left, &right);
            assert_eq!((joined.span.start, joined.span.stop), (1, stop));
            assert_eq!(joined.values.len(), stop - 1);
            assert!(!joined.trailing_comma);
        }
    }
}
