use std::io::{self, BufWriter, Write};

use seedbed_php::{closing_width, label_end, read_comment, read_punctuation, variable_end};

fn skip_blanks(source: &[u8], mut pos: usize) -> usize {
    while matches!(source.get(pos), Some(b' ' | b'\t')) {
        pos += 1;
    }
    pos
}

fn int_cast(source: &[u8], start: usize) -> Option<usize> {
    if source.get(start) != Some(&b'(') {
        return None;
    }
    let word = skip_blanks(source, start + 1);
    let end = label_end(source, word)?;
    if !source[word..end].eq_ignore_ascii_case(b"int") {
        return None;
    }
    let close = skip_blanks(source, end);
    (source.get(close) == Some(&b')')).then_some(close + 1)
}

fn heredoc_header(source: &[u8], start: usize) -> Option<usize> {
    if !source.get(start..)?.starts_with(b"<<<") {
        return None;
    }
    let pos = skip_blanks(source, start + 3);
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
    if let Some(stop) = int_cast(source, start) {
        return Some((381, stop));
    }
    if let Some(stop) = heredoc_header(source, start) {
        return Some((398, stop));
    }
    read_punctuation(source, start)
}

fn check(row: &str) -> io::Result<()> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, row.to_owned());
    let mut fields = row.split_ascii_whitespace();
    let mut number = || {
        fields
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .ok_or_else(invalid)
    };
    let (start, token, stop, parse) = (number()?, number()?, number()?, number()?);
    let source = fields
        .map(str::parse)
        .collect::<Result<Vec<u8>, _>>()
        .map_err(|_| invalid())?;
    if parse > 1 || start < 6 || start >= stop || stop > source.len() {
        return Err(invalid());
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

fn main() -> io::Result<()> {
    let mut output = BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let row = line?;
        check(&row)?;
        writeln!(output, "{row}")?;
    }
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::check;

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
