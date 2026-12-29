#![no_std]

mod identifier;
mod input;

pub use crate::identifier::starts_identifier;
pub use crate::input::{Scalar, read_scalar};
