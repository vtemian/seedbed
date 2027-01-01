use std::io::{self, BufRead, Write};

use seedbed_rust::identifier_or_keyword_end;

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut fields = line.split_ascii_whitespace();
        let pos = fields
            .next()
            .ok_or(io::ErrorKind::InvalidInput)?
            .parse()
            .map_err(|_| io::ErrorKind::InvalidInput)?;
        let bytes = fields
            .map(str::parse)
            .collect::<Result<Vec<u8>, _>>()
            .map_err(|_| io::ErrorKind::InvalidInput)?;
        writeln!(out, "{}", identifier_or_keyword_end(&bytes, pos))?;
    }
    out.flush()
}
