#![no_std]

mod escape;
mod identifier;
mod input;
mod run;

pub use crate::escape::read_escaped;
pub use crate::identifier::starts_identifier;
pub use crate::input::{Scalar, read_scalar};
pub use crate::run::{CssRun, run_end};
