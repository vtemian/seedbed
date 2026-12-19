use std::env;
use std::io::{self, Write};
use std::str::FromStr;

use seedbed_typescript::scan_line_terminator_sequence;

fn decimal<T: FromStr>(field: &str) -> io::Result<T> {
    if !field.as_bytes().iter().all(u8::is_ascii_digit) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    field.parse().map_err(|_| io::ErrorKind::InvalidData.into())
}

fn main() -> io::Result<()> {
    if env::args_os().skip(1).ne(["line"]) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: ts_scan line",
        ));
    }
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let mut fields = line.split(' ');
        let pos = decimal(fields.next().ok_or(io::ErrorKind::InvalidData)?)?;
        let bytes = fields.map(decimal).collect::<io::Result<Vec<u8>>>()?;
        match scan_line_terminator_sequence(&bytes, pos) {
            Some(stop) => writeln!(output, "{stop}")?,
            None => writeln!(output, "none")?,
        }
    }
    output.flush()
}
