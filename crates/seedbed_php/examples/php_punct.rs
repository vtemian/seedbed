use std::io::{self, BufWriter, Write};

use seedbed_php::{closing_width, read_comment, read_punctuation, variable_end};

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
