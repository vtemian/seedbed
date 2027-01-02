use std::io::{self, BufRead, Write};

use seedbed_rust::LifetimeError::{QuotedRaw, ReservedRaw, UnknownPrefix};
use seedbed_rust::{identifier_or_keyword_end, raw_identifier, raw_lifetime};

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut fields = line.split_ascii_whitespace();
        let first = fields.next().ok_or(io::ErrorKind::InvalidInput)?;
        let offset = if matches!(first, "raw" | "life") {
            fields.next().ok_or(io::ErrorKind::InvalidInput)?
        } else {
            first
        };
        let pos = offset.parse().map_err(|_| io::ErrorKind::InvalidInput)?;
        let bytes = fields
            .map(str::parse)
            .collect::<Result<Vec<u8>, _>>()
            .map_err(|_| io::ErrorKind::InvalidInput)?;
        if first == "life" {
            match raw_lifetime(&bytes, pos) {
                Ok(Some(stop)) => writeln!(out, "raw_lifetime {stop}")?,
                Err(ReservedRaw(stop)) => writeln!(out, "reserved {stop}")?,
                Err(UnknownPrefix(stop)) => writeln!(out, "unknown {stop}")?,
                Err(QuotedRaw(stop)) => writeln!(out, "quoted {stop}")?,
                Ok(None) => writeln!(out, "miss")?,
            }
        } else if first == "raw" {
            match raw_identifier(&bytes, pos) {
                Ok(Some(stop)) => writeln!(out, "raw_word {stop}")?,
                Err(stop) => writeln!(out, "reserved {stop}")?,
                Ok(None) => writeln!(out, "miss")?,
            }
        } else {
            writeln!(out, "{}", identifier_or_keyword_end(&bytes, pos))?;
        }
    }
    out.flush()
}
