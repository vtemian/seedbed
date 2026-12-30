#![no_std]

extern crate alloc;

mod body;
mod classify;
mod comment;
mod escape;
mod file;
mod head;
mod ident;
mod identifier;
mod input;
mod links;
mod marker;
mod number;
mod prefixed;
mod priority;
mod quoted;
mod row;
mod run;
mod scan;
mod spelling;
mod token;
mod tokenize;
mod url;

pub use crate::body::check_body;
pub use crate::classify::classify;
pub use crate::comment::comment_token;
pub use crate::escape::read_escaped;
pub use crate::file::check;
pub use crate::head::declaration_head;
pub use crate::ident::ident_like;
pub use crate::identifier::starts_identifier;
pub use crate::input::{Scalar, read_scalar};
pub use crate::links::{CssLinks, component_end, component_links};
pub use crate::marker::marker_token;
pub use crate::number::{number_end, numeric_token};
pub use crate::prefixed::prefixed_token;
pub use crate::priority::is_important;
pub use crate::quoted::string_token;
pub use crate::row::{CssBranch, CssNodeKind, Row, valid_body_row};
pub use crate::run::{CssRun, run_end};
pub use crate::scan::scan;
pub use crate::spelling::name_matches;
pub use crate::token::{CssKind, Token, fallback_token};
pub use crate::tokenize::tokenize;
pub use crate::url::unquoted_url;
