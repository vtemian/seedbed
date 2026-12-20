use crate::source::read_byte;
use crate::token::TokenKind;
use crate::tree::walk::{Event, Walk};
use crate::tree::{Arena, NodeId, NodeKind};

fn has_escape(src: &[u8], pos: usize, width: usize) -> bool {
    let mut i = pos;
    let mut left = width;
    while left > 0 {
        let Some(step) = read_byte(src, i) else {
            return false;
        };
        if step.value == b'\\' {
            return true;
        }
        i = step.next;
        left -= 1;
    }
    false
}

fn keyword_width(kind: &NodeKind) -> usize {
    if let NodeKind::VariableDeclarationList { keyword, .. } = kind {
        return if *keyword == TokenKind::KwConst { 5 } else { 0 };
    }
    if matches!(kind, NodeKind::IfStatement { .. }) {
        return 2;
    }
    if matches!(kind, NodeKind::NumberKeyword) {
        return 6;
    }
    0
}

fn keyword_escape(src: &[u8], arena: &Arena, id: NodeId) -> Option<usize> {
    if let Some(node) = arena.node(id)
        && has_escape(src, node.span.start, keyword_width(&node.kind))
    {
        return Some(node.span.start);
    }
    None
}

pub(super) fn first_keyword_escape(src: &[u8], arena: &Arena, root: NodeId) -> Option<usize> {
    if !has_escape(src, 0, src.len()) {
        return None;
    }
    let mut walk = Walk::from_root(root);
    loop {
        match walk.next(arena) {
            Ok(Some(Event::Enter(id))) => {
                if let Some(offset) = keyword_escape(src, arena, id) {
                    return Some(offset);
                }
            }
            Ok(Some(Event::Leave(_))) => {}
            Ok(None) | Err(_) => return None,
        }
    }
}
