#![no_std]

extern crate alloc;

mod check;
mod error;
mod lexer;
mod packed;
mod parser;
mod text;
mod token;
mod tree;

pub use check::{check, parse_checked, parse_checked_packed};
pub use error::{LexError, ParseError};
pub use lexer::{tokenize, tokenize_packed};
pub use packed::PackedTokens;
pub use parser::dispatch::{self, Rule};
pub use parser::{
    NameDefaultPair, RuleMatch, RuleValue, SlashWithDefault, StarEtc, parse, parse_rule,
};
pub use text::TextRange;
pub use token::{Token, TokenKind};
pub use tree::{
    Alias, Arg, Arguments, BoolOperator, CmpOperator, CmpOperatorList, Comprehension,
    ExceptHandler, Expr, ExprContext, IdentifierList, Keyword, Literal, LiteralKind, MatchCase,
    Mod, Node, NodeId, NodeKind, NodeList, Operator, OptionalNodeList, Pattern, Stmt, Tree,
    TypeIgnore, TypeParam, UnaryOperator, WithItem,
};
