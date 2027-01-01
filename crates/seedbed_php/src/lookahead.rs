use crate::keyword::starts_word;
use crate::label::label_byte;
use crate::read_byte;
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

fn word_follows(source: &[u8], pos: usize, from_word: bool) -> bool {
    if !from_word {
        return match read_byte(source, pos) {
            Some(b) => label_byte(b, false),
            None => false,
        };
    }
    if !starts_word(source, pos, b"from") {
        return false;
    }
    match read_byte(source, pos + 4) {
        Some(b) => !label_byte(b, true),
        None => true,
    }
}

fn last_word(source: &[u8], mut pos: usize, from_word: bool) -> Option<usize> {
    let mut q = initial();
    let mut allow = false;
    let mut found = None;
    while pos < source.len() {
        if !live(&q) {
            break;
        }
        if q.ready & allow && word_follows(source, pos, from_word) {
            found = Some(pos);
        }
        q = advance(&q, source[pos]);
        pos += 1;
        allow = true;
    }
    found
}

#[must_use]
pub fn after_yield(source: &[u8], pos: usize) -> (u16, usize) {
    match last_word(source, pos, true) {
        Some(start) => (282, start + 4),
        None => (281, pos),
    }
}

#[must_use]
pub fn after_enum(source: &[u8], pos: usize) -> u16 {
    if let Some(start) = last_word(source, pos, false) {
        if starts_word(source, start, b"extends") | starts_word(source, start, b"implements") {
            return 262;
        }
        return 339;
    }
    262
}

#[cfg(test)]
mod tests {
    use super::{after_ampersand, after_enum, after_yield};

    #[test]
    fn yield_from_requires_gap_and_delimiter() {
        assert_eq!(after_yield(b"yield/**/fROm", 5), (282, 13));
        assert_eq!(after_yield(b"yieldfrom", 5), (281, 5));
        assert_eq!(after_yield(b"", usize::MAX), (281, usize::MAX));
        for b in u8::MIN..=u8::MAX {
            let mut source = *b" from ";
            source[5] = b;
            let part = b.is_ascii_alphanumeric() || b == b'_' || b >= 128;
            assert_eq!(
                after_yield(&source, 0),
                if part { (281, 0) } else { (282, 5) }
            );
        }
    }

    #[test]
    fn enum_requires_name_and_excludes_prefixes() {
        assert_eq!(after_enum(b"enum/**/\xff", 4), 339);
        assert_eq!(after_enum(b"enum 9", 4), 262);
        assert_eq!(after_enum(b"enumX", 4), 262);
        assert_eq!(after_enum(b"enum ExTENDsX", 4), 262);
        assert_eq!(after_enum(b"enum Implements", 4), 262);
        assert_eq!(after_enum(b"enum implement", 4), 339);
        assert_eq!(after_enum(b"enum", usize::MAX), 262);
    }

    #[test]
    fn last_eligible_word_wins() {
        assert_eq!(after_enum(b"#\nA\nextendsX", 0), 262);
        assert_eq!(after_enum(b"#\nimplements\nB", 0), 339);
        assert_eq!(after_yield(b"yield#\nfrom $x\nfrom $y", 5), (282, 19));
        assert_eq!(after_yield(b"yield#\nfrom\nfrom2", 5), (282, 11));
    }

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
