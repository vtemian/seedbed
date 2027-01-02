#![no_std]

extern crate alloc;

mod body;
mod classify;
mod comment;
mod dispatch;
mod escape;
mod file;
mod head;
mod ident;
mod identifier;
mod input;
mod links;
mod marker;
mod number;
mod parser;
mod prefixed;
mod priority;
mod quoted;
mod row;
mod run;
mod scan;
mod selectors;
mod spelling;
mod stylesheet;
mod token;
mod tokenize;
mod url;

pub use crate::body::check_body;
pub use crate::classify::classify;
pub use crate::comment::comment_token;
pub use crate::dispatch::{CssAction, action, open_group};
pub use crate::escape::read_escaped;
pub use crate::file::check;
pub use crate::head::declaration_head;
pub use crate::ident::ident_like;
pub use crate::identifier::starts_identifier;
pub use crate::input::{Scalar, read_scalar};
pub use crate::links::{CssLinks, component_end, component_links};
pub use crate::marker::marker_token;
pub use crate::number::{number_end, numeric_token};
pub use crate::parser::parse;
pub use crate::prefixed::prefixed_token;
pub use crate::priority::is_important;
pub use crate::quoted::string_token;
pub use crate::row::{CssBranch, CssNodeKind, Row, valid_body_row};
pub use crate::run::{CssRun, run_end};
pub use crate::scan::scan;
pub use crate::selectors::{
    CssAnb, CssAnbToken, CssArgument, CssAttribute, CssAttributeCursor, CssNTerm, CssPosition,
    CssPseudo, CssPseudoContext, CssSelectorCursor, CssSelectorDiagnostic, CssSelectorIssue,
    CssSelectorMember, CssSubject, advance_attribute, advance_member, advance_selector,
    anb_complete, anb_step, anb_token, argument_complete, argument_step, attribute_complete,
    attribute_step, n_term, namespace_bound, pseudo_role, pseudo_step, read_pseudo,
    selector_complete, selector_step,
};
pub use crate::spelling::{name_matches, name_prefix_end};
pub use crate::stylesheet::parse_checked;
pub use crate::token::{CssKind, Token, fallback_token};
pub use crate::tokenize::tokenize;
pub use crate::url::unquoted_url;
