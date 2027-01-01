use std::env;
use std::io::{self, BufWriter, Write};

use seedbed_php::{
    NameShape, after_ampersand, after_enum, after_visibility, after_yield, keyword_candidate,
    label_end, read_name, variable_end,
};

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
    check_row(row, false)
}

fn check_lookahead(row: &str) -> io::Result<()> {
    check_row(row, true)
}

fn visibility(source: &[u8], start: usize) -> Option<(usize, usize)> {
    let name = read_name(source, start)?;
    let id = match name.shape {
        NameShape::Simple => keyword_candidate(&source[start..name.stop]),
        NameShape::Qualified => 265,
        NameShape::Separator | NameShape::Absolute | NameShape::Relative => return None,
    };
    let (token, stop) = after_visibility(source, name.stop, id);
    Some((usize::from(token), stop))
}

fn check_row(row: &str, lookahead: bool) -> io::Result<()> {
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
    if parse > 1 || start > source.len() || (!lookahead && start == source.len()) {
        return Err(invalid());
    }
    let actual = match (lookahead, mode) {
        (false, 0) => label_end(&source, start).map(|j| (262, j)),
        (false, 1) => variable_end(&source, start).map(|j| (266, j)),
        (false, 2) => read_name(&source, start).map(|n| (kind(&n.shape), n.stop)),
        (true, 0 | 4) if &source[..start] == b"<?php $a &" => {
            Some((usize::from(after_ampersand(&source, start)), start))
        }
        (true, 1) if &source[..start] == b"<?php YiELd" => {
            let (id, end) = after_yield(&source, start);
            Some((usize::from(id), end))
        }
        (true, 2) if &source[..start] == b"<?php eNUm" => {
            Some((usize::from(after_enum(&source, start)), start))
        }
        (true, 3) if &source[..start] == b"<?php class C { " => {
            Some(visibility(&source, start).ok_or_else(invalid)?)
        }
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
        (Some("--lookahead"), None) => check_lookahead,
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
    use super::{check_keyword, check_lookahead, check_name};

    #[test]
    fn lookahead_prefix_and_end() {
        let src = "60 63 112 104 112 32 89 105 69 76 100 32 102 114 111 109";
        assert!(check_lookahead(&format!("1 11 282 16 0 {src}")).is_ok());
        assert!(check_lookahead(&format!("1 11 282 16 1 {src} 32 49 59")).is_ok());
        for header in [
            "2 11 282 16 0",
            "1 10 282 16 0",
            "1 11 281 16 0",
            "1 11 282 15 0",
            "1 11 282 16 2",
        ] {
            assert!(check_lookahead(&format!("{header} {src}")).is_err());
        }
    }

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
