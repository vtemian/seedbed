use std::borrow::Cow;

use seedbed_python::{Literal, LiteralKind};

use crate::number::{self, Integer};
use crate::string::Strings;

#[derive(Clone, Debug, PartialEq)]
pub enum Constant<'ast> {
    Text(Cow<'ast, str>),
    Bytes(Vec<u8>),
    Integer(Integer),
    Float(f64),
    Imaginary(f64),
    Bool(bool),
    None,
    Ellipsis,
}

pub(crate) fn constant<'ast>(
    strings: &Strings<'ast>,
    literal: Literal,
    text: &str,
) -> Constant<'ast> {
    match literal.kind {
        LiteralKind::Str => Constant::Text(strings.text(literal.range)),
        LiteralKind::Bytes => Constant::Bytes(strings.bytes(literal.range)),
        LiteralKind::Int => Constant::Integer(Integer::read(text)),
        LiteralKind::Float => Constant::Float(number::float(text)),
        LiteralKind::Complex => Constant::Imaginary(number::imaginary(text)),
        LiteralKind::True => Constant::Bool(true),
        LiteralKind::False => Constant::Bool(false),
        LiteralKind::None => Constant::None,
        LiteralKind::Ellipsis => Constant::Ellipsis,
    }
}
