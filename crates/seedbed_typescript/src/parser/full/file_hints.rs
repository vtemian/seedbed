use crate::scanner::scan;
use crate::token::{Goal, Mode, TokenKind};

#[derive(Clone, Copy)]
pub struct Hints {
    pub dynamic: bool,
    pub import_meta: bool,
}

pub(super) fn empty() -> Hints {
    Hints {
        dynamic: false,
        import_meta: false,
    }
}

pub(super) fn merge(a: Hints, b: Hints) -> Hints {
    Hints {
        dynamic: a.dynamic || b.dynamic,
        import_meta: a.import_meta || b.import_meta,
    }
}

pub(super) fn defer(src: &[u8], mode: Mode, stop: usize) -> bool {
    match scan(src, stop, Goal::Normal, mode) {
        Ok(t) => matches!(t.kind, TokenKind::LeftParen | TokenKind::Less),
        Err(_) => false,
    }
}
