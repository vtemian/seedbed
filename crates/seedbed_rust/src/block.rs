use crate::line::after_byte;

pub(crate) fn after_pair(src: &[u8], pos: usize, first: u8, second: u8) -> Option<usize> {
    if let Some(next) = after_byte(src, pos, first) {
        after_byte(src, next, second)
    } else {
        None
    }
}

#[must_use]
pub fn block_end(src: &[u8], mut pos: usize) -> Option<usize> {
    let mut depth = 0_usize;
    while pos < src.len() {
        if let Some(next) = after_pair(src, pos, b'/', b'*') {
            depth += 1;
            pos = next;
        } else if let Some(next) = after_pair(src, pos, b'*', b'/') {
            if depth == 0 {
                return Some(next);
            }
            depth -= 1;
            pos = next;
        } else {
            pos += 1;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{after_pair, block_end};

    fn remainder(src: &[u8]) -> Option<&[u8]> {
        match src {
            [b'*', b'/', rest @ ..] => Some(rest),
            [b'/', b'*', rest @ ..] => remainder(remainder(rest)?),
            [_, rest @ ..] => remainder(rest),
            [] => None,
        }
    }

    fn check_word(src: &mut [u8], mut word: usize) {
        for byte in &mut *src {
            *byte = b"/*x"[word % 3];
            word /= 3;
        }
        let end = remainder(src).map(|rest| src.len() - rest.len());
        assert_eq!(block_end(src, 0), end, "{src:?}");
    }

    #[test]
    fn first_balanced_close() {
        let mut src = [0; 9];
        let mut count = 1;
        for len in 0..=src.len() {
            for word in 0..count {
                check_word(&mut src[..len], word);
            }
            count *= 3;
        }
    }

    #[test]
    fn nested_and_overlapping_pairs() {
        assert_eq!(after_pair(b"/*", 0, b'/', b'*'), Some(2));
        assert_eq!(after_pair(b"/", 0, b'/', b'*'), None);
        assert_eq!(after_pair(b"/*", usize::MAX, b'/', b'*'), None);
        assert_eq!(block_end(b"/**/*/", 2), Some(4));
        assert_eq!(block_end(b"/*/**/*/", 2), Some(8));
        assert_eq!(block_end(b"/*/", 2), None);
        assert_eq!(block_end(b"/*/*/", 2), None);
        assert_eq!(block_end(b"/* /* */", 2), None);
        assert_eq!(block_end(b"*/", usize::MAX), None);
        let mut src = [0; 8192];
        for pair in src[..4096].chunks_exact_mut(2) {
            pair.copy_from_slice(b"/*");
        }
        for pair in src[4096..].chunks_exact_mut(2) {
            pair.copy_from_slice(b"*/");
        }
        assert_eq!(block_end(&src, 2), Some(8192));
        assert_eq!(block_end(&src[..8191], 2), None);
    }
}
