#[path = "../../../rattle/python/examples/projects/driver.rt"]
mod driver;

use std::hint::black_box;

use seedbed_python::{parse_checked, tokenize};

fn parse(bytes: &[u8]) -> Option<usize> {
    let tokens = tokenize(bytes).ok()?;
    let tree = parse_checked(bytes, &tokens).ok()?;
    let count = tokens.len();
    drop(black_box((tree, tokens)));
    Some(count)
}

fn main() -> std::io::Result<()> {
    driver::run(parse)
}
