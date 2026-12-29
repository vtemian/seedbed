#![no_std]

mod escape;
mod identifier;
mod input;

pub use crate::escape::read_escaped;
pub use crate::identifier::starts_identifier;
pub use crate::input::{Scalar, read_scalar};
