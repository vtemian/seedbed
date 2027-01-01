use crate::tags::byte_is;
use crate::whitespace::space;

struct Bodies {
    line: bool,
    block: bool,
    star: bool,
}

struct States {
    ready: bool,
    hash: bool,
    slash: bool,
    bodies: Bodies,
}

fn initial() -> States {
    States {
        ready: true,
        hash: false,
        slash: false,
        bodies: Bodies {
            line: false,
            block: false,
            star: false,
        },
    }
}

fn live(q: &States) -> bool {
    q.ready | q.hash | q.slash | q.bodies.line | q.bodies.block | q.bodies.star
}

#[expect(
    clippy::needless_bitwise_bool,
    reason = "update all six active states without short-circuit branches in the translation"
)]
fn advance(q: &States, b: u8) -> States {
    let eol = (b == b'\n') | (b == b'\r');
    let slash = b == b'/';
    let star = b == b'*';
    let valid = b != 0;
    let end_line = (q.hash | q.bodies.line) & eol;
    let end_block = q.bodies.star & slash;
    let start_line = (q.hash & valid & (b != b'[')) | (q.slash & slash);
    let in_block = q.bodies.block | (q.bodies.star & !slash);
    States {
        ready: (q.ready & space(b)) | end_line | end_block,
        hash: q.ready & (b == b'#'),
        slash: q.ready & slash,
        bodies: Bodies {
            line: start_line | (q.bodies.line & valid & !eol),
            block: (q.slash & star) | (in_block & valid & !star),
            star: (q.bodies.block | q.bodies.star) & star,
        },
    }
}

fn variable_follows(source: &[u8], pos: usize) -> bool {
    byte_is(source, pos, 0, b'$')
        | (byte_is(source, pos, 0, b'.')
            & byte_is(source, pos, 1, b'.')
            & byte_is(source, pos, 2, b'.'))
}

#[must_use]
pub fn after_ampersand(source: &[u8], mut pos: usize) -> u16 {
    let mut q = initial();
    while pos < source.len() {
        if !live(&q) {
            break;
        }
        if q.ready && variable_follows(source, pos) {
            return 409;
        }
        q = advance(&q, source[pos]);
        pos += 1;
    }
    410
}

#[cfg(test)]
mod tests {
    use super::after_ampersand;

    #[test]
    fn dollar_or_ellipsis_after_trivia() {
        for suffix in [
            b"$".as_slice(),
            b"$9",
            b"...",
            b"\t/***/ ...",
            b"//?>\n$",
            b"/*\xff*/$",
        ] {
            assert_eq!(after_ampersand(suffix, 0), 409);
        }
        for suffix in [
            b"".as_slice(),
            b".",
            b"..",
            b".. $",
            b"/*/$",
            b"/*\0*/$",
            b"//\0\n$",
            b"#[A]\n$",
        ] {
            assert_eq!(after_ampersand(suffix, 0), 410);
        }
        assert_eq!(after_ampersand(b"&$", 2), 410);
        assert_eq!(after_ampersand(b"&$", usize::MAX), 410);
    }

    #[test]
    fn ambiguous_hash_comment() {
        assert_eq!(after_ampersand(b"&#\n$x\nother", 1), 409);
        assert_eq!(after_ampersand(b"&#\nabc\n...", 1), 409);
        assert_eq!(after_ampersand(b"&#\r\nabc\n...", 1), 410);
        assert_eq!(after_ampersand(b"&#\n/*\n$\n*/", 1), 409);
        assert_eq!(after_ampersand(b"&#\n/*\n*/$", 1), 409);
    }

    #[test]
    fn long_gap() {
        let mut source = b" #\n/*\n*/".repeat(50_000);
        assert_eq!(after_ampersand(&source, 0), 410);
        source.push(b'$');
        assert_eq!(after_ampersand(&source, 0), 409);
    }
}
