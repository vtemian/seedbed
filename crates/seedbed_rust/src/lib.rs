#![no_std]

extern crate alloc;

mod block;
mod cursor;
mod initial;
mod input;
mod line;
mod parser;
mod shebang;
mod spelling;
mod stream;
mod terminal;
mod token;
mod trivia;
mod unicode;
mod whitespace;
mod word;

pub use block::{BlockError, block_comment, block_end};
pub use cursor::next_significant;
pub use initial::scan_initial;
pub use input::utf8::{decode_at, validate_utf8};
pub use input::{ByteStep, normalized_byte, read_character, source_start};
pub use line::{CommentStyle, first_bare_cr, line_comment, line_end};
pub use parser::{InitialFile, InitialFunction, parse_initial};
pub use shebang::source_prefix;
pub use spelling::spells;
pub use stream::tokenize_initial;
pub use terminal::{InitialError, InitialTerminal, Span, demand_initial};
pub use token::{LexError, LexIssue, Token, TokenKind, pack_token, token_span};
pub use trivia::{scan_trivia, trivia_end};
pub use unicode::{xid_continue, xid_start};
pub use whitespace::whitespace_end;
pub use word::{
    LifetimeError, ascii_word_end, identifier_or_keyword_end, raw_identifier, raw_lifetime,
};
