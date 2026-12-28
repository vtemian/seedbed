use alloc::vec::Vec;

use crate::parser::reader::Ahead;
use crate::token::Mode;

const SLOTS: usize = 64;

pub(super) struct Tokens {
    slots: Vec<Ahead>,
}

impl Tokens {
    pub(super) fn new(src: &[u8], mode: Mode) -> Self {
        let mut slots = Vec::with_capacity(SLOTS);
        while slots.len() < SLOTS {
            slots.push(Ahead::read(src, usize::MAX, mode));
        }
        Self { slots }
    }

    pub(super) fn load(&mut self, src: &[u8], pos: usize, mode: Mode) {
        let slot = pos % SLOTS;
        if self.slots[slot].pos != pos {
            self.slots[slot] = Ahead::read(src, pos, mode);
        }
    }

    pub(super) fn at(&self, pos: usize) -> &Ahead {
        &self.slots[pos % SLOTS]
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::{SLOTS, Tokens};
    use crate::Mode;

    #[test]
    fn positions_that_share_a_slot_replace_each_other() {
        let mut src = vec![b' '; SLOTS];
        src.extend_from_slice(b"x");
        let mut tokens = Tokens::new(&src, Mode::Ts);
        for pos in [0, SLOTS, 0, 1, SLOTS + 1] {
            tokens.load(&src, pos, Mode::Ts);
            assert_eq!(tokens.at(pos).pos, pos);
        }
    }
}
