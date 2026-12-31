use std::hint::black_box;
use std::io::{self, Read, Write};
use std::time::Instant;

use seedbed_css::{Row, check, parse, parse_checked, tokenize};

fn run(mode: &str, src: &[u8], rows: &[Row]) -> io::Result<usize> {
    let src = black_box(src);
    match mode {
        "tokenize" => Ok(black_box(tokenize(src)).len()),
        "parse" => Ok(black_box(parse(src)).len()),
        "check" if check(black_box(rows), src.len()) => Ok(rows.len()),
        "checked" => {
            let result = black_box(parse_checked(src)).ok_or(io::ErrorKind::InvalidData)?;
            Ok(result.len())
        }
        _ => Err(io::ErrorKind::InvalidInput.into()),
    }
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let mode = args.next().ok_or(io::ErrorKind::InvalidInput)?;
    let preflight = args.next().as_deref() == Some("--preflight");
    let mut src = Vec::new();
    io::stdin().read_to_end(&mut src)?;
    let rows = if mode == "check" {
        parse(&src)
    } else {
        Vec::new()
    };
    let count = run(&mode, &src, &rows)?;
    let mut times = Vec::new();
    if !preflight {
        if run(&mode, &src, &rows)? != count {
            return Err(io::ErrorKind::InvalidData.into());
        }
        for _ in 0..7 {
            let start = Instant::now();
            let observed = run(&mode, &src, &rows)?;
            let ns = start.elapsed().as_nanos();
            if observed != count {
                return Err(io::ErrorKind::InvalidData.into());
            }
            times.push(ns);
        }
    }
    let status = std::fs::read_to_string("/proc/self/status")?;
    let peak = status
        .lines()
        .find(|line| line.starts_with("VmHWM:"))
        .ok_or(io::ErrorKind::InvalidData)?;
    let mut out = io::stdout().lock();
    writeln!(out, "{} {count} {times:?}", src.len())?;
    writeln!(out, "{peak}")
}
