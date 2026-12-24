use crate::parser::full::{Items, Kind, NodeId, Parser};
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) enum Query {
    Static,
    Async,
    Declare,
    Export,
    Default,
    Accessor,
    Identifier,
}

fn async_keyword(kind: &Kind) -> bool {
    matches!(kind, Kind::AsyncKeyword)
}

fn identifier(kind: &Kind) -> bool {
    matches!(kind, Kind::Identifier)
}

pub(super) fn selected(state: &Parser, id: NodeId, find: Query) -> bool {
    let Some(node) = state.node(id) else {
        return false;
    };
    if async_keyword(&node.kind) {
        return matches!(find, Query::Async);
    }
    if identifier(&node.kind) {
        return matches!(find, Query::Identifier);
    }
    let Kind::Modifier(k) = node.kind else {
        return false;
    };
    match find {
        Query::Static => k == TokenKind::KwStatic,
        Query::Async => k == TokenKind::KwAsync,
        Query::Declare => k == TokenKind::KwDeclare,
        Query::Export => k == TokenKind::KwExport,
        Query::Default => k == TokenKind::KwDefault,
        Query::Accessor => k == TokenKind::KwAccessor,
        Query::Identifier => false,
    }
}

pub(super) fn any(state: &Parser, items: &Items, find: Query) -> bool {
    let mut i = 0;
    while i < items.values.len() {
        if selected(state, items.values[i], find) {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn search(state: &Parser, items: &Items, asynchronous: bool) -> bool {
    if asynchronous {
        any(state, items, Query::Async)
    } else {
        any(state, items, Query::Static)
    }
}

pub(super) fn contains(state: &Parser, items: &Items) -> bool {
    search(state, items, false)
}

#[cfg(test)]
mod tests {
    use super::{Query, any, contains, search};
    use crate::Mode;
    use crate::full::{Context, Parser, Request, parse_modifier_list};

    #[test]
    fn only_a_consumed_async_counts() {
        let q = Request {
            pos: 0,
            depth: 2,
            context: Context::root(),
        };
        for (src, expected) in [("public async *f", true), ("public async()", false)] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(mods) = parse_modifier_list(src.as_bytes(), &mut s, q) else {
                panic!("expected modifiers")
            };
            assert_eq!(search(&s, &mods, true), expected);
        }
    }

    #[test]
    fn class_modifiers_are_separate_from_the_following_name() {
        let q = Request {
            pos: 0,
            depth: 2,
            context: Context::root(),
        };
        for (src, present, absent) in [
            ("declare accessor", Query::Declare, Query::Accessor),
            ("accessor value", Query::Accessor, Query::Declare),
            ("export default class", Query::Default, Query::Identifier),
            ("export class", Query::Export, Query::Default),
        ] {
            let mut state = Parser::empty(Mode::Ts);
            let Ok(items) = parse_modifier_list(src.as_bytes(), &mut state, q) else {
                panic!("expected modifiers in {src}")
            };
            assert!(any(&state, &items, present), "{src}");
            assert!(!any(&state, &items, absent), "{src}");
        }
    }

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
