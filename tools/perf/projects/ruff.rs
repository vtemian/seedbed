#[path = "../../../rattle/python/examples/projects/driver.rt"]
mod driver;

use std::hint::black_box;

use ruff_python_ast::{PySourceType, PythonVersion};
use ruff_python_parser::{ParseOptions, parse_unchecked};

fn parse(bytes: &[u8]) -> Option<usize> {
    let source = std::str::from_utf8(bytes).ok()?;
    let options =
        ParseOptions::from(PySourceType::Python).with_target_version(PythonVersion::PY314);
    let module = parse_unchecked(source, options).try_into_module()?;
    let tokens = module.tokens().len();
    let valid = module.has_no_syntax_errors();
    drop(black_box(module));
    valid.then_some(tokens)
}

fn main() -> std::io::Result<()> {
    driver::run(parse)
}
