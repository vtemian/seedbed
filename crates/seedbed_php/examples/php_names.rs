use std::env;
use std::io::{self, BufWriter, Write};

use seedbed_php::{NameShape, keyword_candidate, label_end, read_name, variable_end};

fn kind(shape: &NameShape) -> usize {
    match shape {
        NameShape::Simple => 262,
        NameShape::Absolute => 263,
        NameShape::Relative => 264,
        NameShape::Qualified => 265,
        NameShape::Separator => 403,
    }
}

fn check_name(row: &str) -> io::Result<()> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, row.to_owned());
    let mut fields = row.split_ascii_whitespace();
    let mut number = || {
        fields
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .ok_or_else(invalid)
    };
    let (mode, start, token, stop, parse) = (number()?, number()?, number()?, number()?, number()?);
    let source = fields
        .map(str::parse)
        .collect::<Result<Vec<u8>, _>>()
        .map_err(|_| invalid())?;
    if parse > 1 || start >= source.len() {
        return Err(invalid());
    }
    let actual = match mode {
        0 => label_end(&source, start).map(|j| (262, j)),
        1 => variable_end(&source, start).map(|j| (266, j)),
        2 => read_name(&source, start).map(|n| (kind(&n.shape), n.stop)),
        _ => return Err(invalid()),
    };
    if actual.unwrap_or_default() != (token, stop) {
        return Err(io::Error::other(format!(
            "Rust gave {actual:?} for PHP row {row}"
        )));
    }
    Ok(())
}

fn check_keyword(row: &str) -> io::Result<()> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, row.to_owned());
    let (token, text) = row.split_once(' ').ok_or_else(invalid)?;
    let expected = token.parse::<u16>().map_err(|_| invalid())?;
    let bytes = text
        .split_ascii_whitespace()
        .map(str::parse)
        .collect::<Result<Vec<u8>, _>>()
        .map_err(|_| invalid())?;
    if bytes.is_empty() {
        return Err(invalid());
    }
    let actual = keyword_candidate(&bytes);
    if actual != expected {
        return Err(io::Error::other(format!(
            "Rust gave {actual} for PHP row {row}"
        )));
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let check = match (args.next().as_deref(), args.next()) {
        (None, None) => check_name,
        (Some("--keywords"), None) => check_keyword,
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    };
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
    use super::{check_keyword, check_name};

    #[test]
    fn spelling_and_token_id() {
        assert!(check_keyword("287 105 70").is_ok());
        assert!(check_keyword("262 105 70 255").is_ok());
        assert!(check_keyword("262 105 70").is_err());
        assert!(check_keyword("287 105 256").is_err());
        assert!(check_keyword("287").is_err());
        assert!(check_keyword("262 ").is_err());
    }

    #[test]
    fn absolute_name_and_end() {
        assert!(check_name("2 6 263 8 1 60 63 112 104 112 32 92 88 59").is_ok());
        assert!(check_name("2 6 264 8 1 60 63 112 104 112 32 92 88 59").is_err());
        assert!(check_name("2 6 263 7 1 60 63 112 104 112 32 92 88 59").is_err());
    }
}
