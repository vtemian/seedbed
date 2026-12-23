use crate::parser::full::{Items, Kind, NodeId, Parser};
use crate::token::TokenKind;

fn is_static(state: &Parser, id: NodeId) -> bool {
    let Some(node) = state.node(id) else {
        return false;
    };
    matches!(node.kind, Kind::Modifier(TokenKind::KwStatic))
}

pub(super) fn contains(state: &Parser, items: &Items) -> bool {
    let mut i = 0;
    while i < items.values.len() {
        if is_static(state, items.values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::contains;
    use crate::Mode;
    use crate::full::{Context, Parser, Request, parse_modifier_list};

    #[test]
    fn only_a_consumed_static_counts() {
        let q = Request {
            pos: 0,
            depth: 2,
            context: Context {
                stop_at_static_block: true,
                ..Context::root()
            },
        };
        let mut state = Parser::empty(Mode::Tsx);
        for (src, expected) in [
            ("static public x", true),
            ("public static readonly x", true),
            ("private static x", true),
            ("public readonly x", false),
            ("private static {", false),
        ] {
            let Ok(items) = parse_modifier_list(src.as_bytes(), &mut state, q) else {
                panic!("expected modifiers")
            };
            assert_eq!(contains(&state, &items), expected);
        }
    }

    #[test]
    fn empty_and_unresolved_items_have_no_static_modifier() {
        let q = Request {
            pos: 0,
            depth: 2,
            context: Context::root(),
        };
        let mut state = Parser::empty(Mode::Ts);
        let Ok(mut items) = parse_modifier_list(b"static x", &mut state, q) else {
            panic!("expected static")
        };
        assert!(!contains(&Parser::empty(Mode::Ts), &items));
        items.values.clear();
        assert!(!contains(&state, &items));
    }
}
