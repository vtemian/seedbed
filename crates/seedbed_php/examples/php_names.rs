use std::io::{self, BufWriter, Write};

use seedbed_php::{NameShape, label_end, read_name, variable_end};

fn kind(shape: &NameShape) -> usize {
    match shape {
        NameShape::Simple => 262,
        NameShape::Absolute => 263,
        NameShape::Relative => 264,
        NameShape::Qualified => 265,
        NameShape::Separator => 403,
    }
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

fn main() -> io::Result<()> {
    let mut output = BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let row = line?;
        check(&row)?;
        writeln!(output, "{row}")?;
    }
    output.flush()
}
