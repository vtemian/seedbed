use super::read_byte;

fn tail_byte(src: &[u8], pos: usize) -> u8 {
    match read_byte(src, pos) {
        Some(step) => step.value,
        None => 0,
    }
}

fn continuation(byte: u8) -> bool {
    matches!(byte, 0x80..=0xBF)
}

fn second_allowed(first: u8, byte: u8) -> bool {
    match first {
        0xE0 => matches!(byte, 0xA0..=0xBF),
        0xED => matches!(byte, 0x80..=0x9F),
        0xF0 => matches!(byte, 0x90..=0xBF),
        0xF4 => matches!(byte, 0x80..=0x8F),
        _ => continuation(byte),
    }
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn decode_at(src: &[u8], pos: usize) -> Option<(u32, usize)> {
    let Some(first) = read_byte(src, pos) else {
        return None;
    };
    let lead = first.value;
    if lead < 0x80 {
        return Some((u32::from(lead), 1));
    }
    if !matches!(lead, 0xC2..=0xF4) {
        return None;
    }
    let second = tail_byte(src, first.next);
    if !second_allowed(lead, second) {
        return None;
    }
    let x = u32::from(lead);
    let y = u32::from(second) - 0x80;
    if lead < 0xE0 {
        return Some(((x - 0xC0) * 0x40 + y, 2));
    }
    let third = tail_byte(src, pos + 2);
    if !continuation(third) {
        return None;
    }
    let z = u32::from(third) - 0x80;
    if lead < 0xF0 {
        return Some(((x - 0xE0) * 0x1000 + y * 0x40 + z, 3));
    }
    let fourth = tail_byte(src, pos + 3);
    if !continuation(fourth) {
        return None;
    }
    let w = u32::from(fourth) - 0x80;
    Some(((x - 0xF0) * 0x4_0000 + y * 0x1000 + z * 0x40 + w, 4))
}

pub fn validate_utf8(src: &[u8]) -> Result<(), usize> {
    let mut pos = 0;
    while pos < src.len() {
        let Some((_, width)) = decode_at(src, pos) else {
            return Err(pos);
        };
        pos += width;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{decode_at, validate_utf8};

    #[test]
    fn every_scalar_and_truncated_prefix() {
        let mut bytes = [0; 6];
        for ch in char::MIN..=char::MAX {
            let width = ch.encode_utf8(&mut bytes[1..]).len();
            assert_eq!(decode_at(&bytes, 1), Some((u32::from(ch), width)));
            for end in 1..=width {
                assert_eq!(decode_at(&bytes[..end], 1), None);
            }
        }
        assert_eq!(decode_at(&bytes, usize::MAX), None);
    }

    #[test]
    fn malformed_leads_and_continuations() {
        for pair in u16::MIN..=u16::MAX {
            let [a, b] = pair.to_be_bytes();
            for tail in [0, 0x7F, 0x80, 0xBF, 0xC0, 0xFF] {
                let src = [a, b, tail, 0x80];
                let end = match core::str::from_utf8(&src) {
                    Ok(_) => src.len(),
                    Err(err) => err.valid_up_to(),
                };
                let text = core::str::from_utf8(&src[..end]).expect("valid prefix");
                let first = text.chars().next().map(|ch| (u32::from(ch), ch.len_utf8()));
                assert_eq!(decode_at(&src, 0), first, "{src:?}");
            }
        }
    }

    #[test]
    fn fourth_byte_and_unaligned_offsets() {
        for last in u8::MIN..=u8::MAX {
            let src = [0xFF, 0xF0, 0x90, 0x80, last];
            let expected = match last {
                0x80..=0xBF => Some((0x1_0000 + u32::from(last - 0x80), 4)),
                _ => None,
            };
            assert_eq!(decode_at(&src, 1), expected);
            assert_eq!(decode_at(&src, 2), None);
            assert_eq!(decode_at(&src, 3), None);
        }
    }

    #[test]
    fn first_invalid_byte_after_mixed_width_prefix() {
        let prefix = "\u{feff}#!λ\r\n/*😀*/\0".as_bytes();
        let mut src = [0; 32];
        src[..prefix.len()].copy_from_slice(prefix);
        for pair in u16::MIN..=u16::MAX {
            let end = prefix.len() + 2;
            src[prefix.len()..end].copy_from_slice(&pair.to_be_bytes());
            let input = &src[..end];
            let expected = core::str::from_utf8(input)
                .map(|_| ())
                .map_err(|error| error.valid_up_to());
            assert_eq!(validate_utf8(input), expected, "{input:?}");
        }
    }

    #[test]
    fn validate_before_normalization_or_comments() {
        assert_eq!(validate_utf8(b""), Ok(()));
        assert_eq!(validate_utf8("a\0λ中😀".as_bytes()), Ok(()));
        assert_eq!(validate_utf8(b"\xED\xA0\x80"), Err(0));
        assert_eq!(validate_utf8(b"\xEF\xBB\xBF#!\x80\n"), Err(5));
        assert_eq!(validate_utf8(b"\r\n//x\xF4\x90\x80\x80\xFF"), Err(5));
        assert_eq!(validate_utf8(b"/*\xF0\x90\x80"), Err(2));
        assert_eq!(validate_utf8(&[b'a'; 8192]), Ok(()));
    }
}
