use std::env;
use std::io::{self, BufWriter, Write};

use seedbed_php::{
    CastStatus, blanks_end, closing_width, label_end, read_cast, read_comment, read_punctuation,
    variable_end,
};

fn heredoc_header(source: &[u8], start: usize) -> Option<usize> {
    if !source.get(start..)?.starts_with(b"<<<") {
        return None;
    }
    let pos = blanks_end(source, start + 3);
    let end = match source.get(pos)? {
        quote @ (b'\'' | b'"') => {
            let close = label_end(source, pos + 1)?;
            if source.get(close)? != quote {
                return None;
            }
            close + 1
        }
        _ => label_end(source, pos)?,
    };
    match source.get(end..)? {
        [b'\r', b'\n', ..] => Some(end + 2),
        [b'\r' | b'\n', ..] => Some(end + 1),
        _ => None,
    }
}

fn probe(source: &[u8], start: usize) -> Option<(u16, usize)> {
    if let Some(comment) = read_comment(source, start, false) {
        return Some((392, comment.stop));
    }
    if let Some(width) = closing_width(source, start) {
        return Some((396, start + width));
    }
    if let Some(stop) = variable_end(source, start) {
        return Some((266, stop));
    }
    if matches!(source.get(start..), Some([b'.', b'0'..=b'9'])) {
        return Some((261, start + 2));
    }
    if let Some(cast) = read_cast(source, start) {
        return Some((cast.kind, cast.stop));
    }
    if let Some(stop) = heredoc_header(source, start) {
        return Some((398, stop));
    }
    read_punctuation(source, start)
}

fn parse(row: &str) -> io::Result<([usize; 4], Vec<u8>)> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, row.to_owned());
    let mut fields = row.split_ascii_whitespace();
    let mut number = || {
        fields
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .ok_or_else(invalid)
    };
    let header = [number()?, number()?, number()?, number()?];
    let source = fields
        .map(str::parse)
        .collect::<Result<Vec<u8>, _>>()
        .map_err(|_| invalid())?;
    Ok((header, source))
}

fn check(row: &str) -> io::Result<()> {
    let ([start, token, stop, parsed], source) = parse(row)?;
    if parsed > 1 || start < 6 || start >= stop || stop > source.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, row.to_owned()));
    }
    let actual = probe(&source, start);
    if actual.map(|(k, end)| (usize::from(k), end)) != Some((token, stop))
        || probe(&source[start..], 0).map(|(k, end)| (usize::from(k), end))
            != Some((token, stop - start))
    {
        return Err(io::Error::other(format!(
            "Rust gave {actual:?} for PHP row {row}"
        )));
    }
    Ok(())
}

fn cast_status(source: &[u8], start: usize) -> (usize, usize, u8) {
    let Some(cast) = read_cast(source, start) else {
        return (40, start + 1, 4);
    };
    let status = match cast.status {
        CastStatus::Ordinary => 0,
        CastStatus::Deprecated => 1,
        CastStatus::Removed => 2,
        CastStatus::Unsupported => 3,
    };
    (usize::from(cast.kind), cast.stop, status)
}

fn check_cast(row: &str) -> io::Result<u8> {
    let ([kind, stop, _, _], source) = parse(row)?;
    if !source.starts_with(b"<?php (") || stop <= 6 || stop > source.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, row.to_owned()));
    }
    let (actual, end, status) = cast_status(&source, 6);
    if (actual, end) != (kind, stop) || cast_status(&source[6..], 0) != (kind, stop - 6, status) {
        return Err(io::Error::other(format!(
            "Rust gave {actual} ending at {end} for PHP cast row {row}"
        )));
    }
    Ok(status)
}

fn main() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let casts = match (args.next().as_deref(), args.next()) {
        (None, None) => false,
        (Some("--casts"), None) => true,
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    };
    let mut output = BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let row = line?;
        if casts {
            write!(output, "{} ", check_cast(&row)?)?;
        } else {
            check(&row)?;
        }
        writeln!(output, "{row}")?;
    }
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::{check, check_cast};

    #[test]
    fn cast_kinds_ends_and_status() {
        for (kind, stop, word, status, issues) in [
            (382, 13, "102 108 111 97 116", 0, "0 0"),
            (382, 14, "68 79 85 66 76 69", 1, "0 382"),
            (382, 12, "82 101 97 108", 2, "2 0"),
            (387, 13, "117 110 115 101 116", 3, "0 0"),
            (40, 7, "105 110 116 10", 4, "1 0"),
        ] {
            let body = format!("{issues} 60 63 112 104 112 32 40 {word} 41 36 120 59");
            let row = format!("{kind} {stop} {body}");
            assert_eq!(check_cast(&row).unwrap(), status);
            assert!(check_cast(&format!("{} {stop} {body}", kind + 1)).is_err());
            assert!(check_cast(&format!("{kind} {} {body}", stop - 1)).is_err());
        }
        assert!(check_cast("40 7 0 0 60 63 112 104 112 32 41").is_err());
        assert!(check_cast("40 7 0 0").is_err());
    }

    #[test]
    fn token_and_absolute_end() {
        let src = "60 63 112 104 112 32 36 120 63 45 62 109 59";
        assert!(check(&format!("8 390 11 1 {src}")).is_ok());
        for header in ["8 389 11 1", "8 390 10 1", "7 390 11 1", "8 390 11 2"] {
            assert!(check(&format!("{header} {src}")).is_err());
        }
    }

    #[test]
    fn longer_competitors_and_near_misses() {
        let src = "60 63 112 104 112 32";
        for (kind, end, bytes, short, first_end) in [
            (381, 11, "40 105 110 116 41 36 120 59", 40, 7),
            (398, 13, "60 60 60 68 79 67 10 68 79 67 59 10", 377, 8),
        ] {
            assert!(check(&format!("6 {kind} {end} 1 {src} {bytes}")).is_ok());
            assert!(check(&format!("6 {short} {first_end} 1 {src} {bytes}")).is_err());
            assert!(check(&format!("6 {kind} {} 1 {src} {bytes}", end - 1)).is_err());
        }
        assert!(check(&format!("6 40 7 1 {src} 40 105 110 116 50 41 59")).is_ok());
        assert!(check(&format!("6 377 8 0 {src} 60 60 60 68 79 67")).is_ok());
    }

    #[test]
    fn competitors_before_punctuation() {
        let src = "60 63 112 104 112 32";
        for (token, bytes, first, parse) in [
            (392, "47 47", 47, 1),
            (396, "63 62", 63, 1),
            (266, "36 97", 36, 0),
            (261, "46 48", 46, 0),
        ] {
            assert!(check(&format!("6 {token} 8 {parse} {src} {bytes}")).is_ok());
            assert!(check(&format!("6 {first} 7 {parse} {src} {bytes}")).is_err());
        }
    }
}
