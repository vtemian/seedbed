use crate::check::{CheckError, check};
use crate::error::ParseError;
use crate::parser::file::parse;
use crate::token::Mode;
use crate::tree::Tree;

pub enum CheckedError {
    Parse(ParseError),
    Check(CheckError),
}

pub fn parse_checked(src: &[u8], mode: Mode) -> Result<Tree, CheckedError> {
    let file = match parse(src, mode) {
        Ok(file) => file,
        Err(e) => return Err(CheckedError::Parse(e)),
    };
    match check(src, &file) {
        Ok(()) => Ok(file),
        Err(e) => Err(CheckedError::Check(e)),
    }
}
