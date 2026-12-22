#![no_std]

extern crate alloc;

mod check;
mod checked;
mod error;
mod name_role;
mod parser;
mod scanner;
mod source;
mod text;
mod token;
mod trace;
mod tree;

pub use crate::check::{CheckError, check};
pub use crate::checked::{CheckedError, parse_checked};
pub use crate::error::{LexError, ParseError, cut};
pub use crate::name_role::NameRole;
pub use crate::parser::atom::{primary_atom, property_name};
pub use crate::parser::binary::{parse_multiplicative, parse_shift};
pub use crate::parser::expression::{
    parse_arrow_function, parse_assignment_expression, parse_concise_body,
    parse_conditional_expression, parse_expression,
};
pub use crate::parser::file::{MAX_DEPTH, parse, parse_file};
pub use crate::parser::full;
pub use crate::parser::head::{ArrowHead, CallHead, arrow_head, call_head};
pub use crate::parser::jsx::{parse_jsx_attribute, parse_jsx_self_closing_element};
pub use crate::parser::postfix::{parse_left_hand_side, parse_primary_expression};
pub use crate::parser::rule::{
    AccessRule, ChainRule, DelimitedRule, ItemsRule, NodeRule, Rule, TerminatorRule,
};
pub use crate::parser::statement::parse_statement;
pub use crate::parser::types::{
    parse_annotation, parse_parameter_list, parse_type, parse_type_arguments, parse_type_parameter,
    parse_type_parameters,
};
pub use crate::parser::variable::parse_variable_statement;
pub use crate::parser::{Delimited, Parsed, Parser, Terminal, look_same_line, terminal};
pub use crate::scanner::conflict::scan_conflict_marker;
pub use crate::scanner::decimal::{
    Exponent, ExponentSign, LegacyInteger, scan_decimal_integer, scan_exponent, scan_fraction,
    scan_legacy_integer,
};
pub use crate::scanner::digits::{DigitRun, Radix, scan_digits};
pub use crate::scanner::escape::{EscapeForm, UnicodeEscape, scan_unicode_escape};
pub use crate::scanner::identifier::{
    IdentifierUnit, is_identifier_part, is_identifier_start, scan_identifier_part,
    scan_identifier_start,
};
pub use crate::scanner::jsx::{
    JsxText, scan_jsx_attribute_string, scan_jsx_delimiter, scan_jsx_text,
};
pub use crate::scanner::keyword::{WordClass, WordHit, scan_contextual_word, scan_keyword};
pub use crate::scanner::name::{
    IdentifierName, NameInfo, replay_unit, scan_identifier_name, scan_jsx_identifier,
    scan_private_identifier,
};
pub use crate::scanner::number::{
    NumericLiteral, scan_bigint, scan_binary_integer, scan_hex_integer, scan_numeric_literal,
    scan_octal_integer,
};
pub use crate::scanner::punctuator::{
    scan_contextual_punctuator, scan_division_punctuator, scan_optional_chain_punctuator,
    scan_punctuator, scan_type_close, scan_type_open, scan_type_prefix,
};
pub use crate::scanner::regexp::{
    RegexpLiteral, scan_regexp_body, scan_regexp_class, scan_regexp_escape, scan_regexp_flags,
    scan_regexp_literal,
};
pub use crate::scanner::space::{scan_line_terminator, scan_white_space, space_run};
pub use crate::scanner::string::{
    DecodedUnit, StringFlags, StringLiteral, StringQuote, Utf16Units, replay_string_unit,
    scan_string_character, scan_string_literal,
};
pub use crate::scanner::string_escape::{
    LegacyEscape, LegacyEscapeKind, StringUnit, StringUnitKind, scan_escape_sequence,
    scan_hex_escape, scan_legacy_escape, scan_line_continuation,
};
pub use crate::scanner::template::{
    TemplateDelimiter, TemplateFlags, TemplateLiteral, TemplateStep, TemplateUnit, TemplateValue,
    replay_template_unit, scan_no_substitution_template, scan_template_escape, scan_template_head,
    scan_template_literal, scan_template_middle, scan_template_step, scan_template_tail,
};
pub use crate::scanner::trivia::{scan_leading, scan_source_start, scan_trivia};
pub use crate::scanner::utf8::{
    ScalarStep, scan_source_character, scan_utf8_sequence, validate_utf8,
};
pub use crate::scanner::{scan, scan_line_terminator_sequence};
pub use crate::source::{ByteStep, read_byte};
pub use crate::text::Span;
pub use crate::token::{Goal, Mode, Token, TokenFlags, TokenKind, Trivia, TriviaKind};
pub use crate::trace::Trace;
pub use crate::tree::children::{Children, WalkError};
pub use crate::tree::walk::{Event, Walk};
pub use crate::tree::{Arena, Items, Node, NodeId, NodeKind, Tree};
