# Verified tokenizer slice

Date: 2026-12-11. Repo: `/Users/whitemonk/projects/ai/seedbed` (GitHub `vtemian/seedbed`, branch `main`).

## Goal

Take a small Python tokenizer from Rust source to machine-checked Lean proofs, end to end, with
`make check` failing whenever the Rust and the proofs drift apart.

## Approach

Write a tokenizer for a slice of Python (names, integers, a few operators, comments, newlines,
brackets, indentation) in `crates/seedbed_python`, and compare it with CPython's `tokenize` on
fixtures. Translate the crate to Lean with Charon and Aeneas, commit the generated Lean, and prove
two things about it: it returns on every input without panicking, and the tokens it returns cover
the source in order with nothing but spaces between them. The point of this milestone is to learn
what a proof costs and which Rust the toolchain really accepts, before the full grammar is built
on the same pipeline.

## Tech stack

- Rust 1.96.0 (pinned in `rust-toolchain.toml`), edition 2024, `#![no_std]` plus `alloc`.
- Charon and Aeneas from one pinned Aeneas nightly release (prebuilt for macOS aarch64; the
  tarball bundles Charon and the Lean library). Charon builds the crate with its own Rust nightly
  (`nightly-2026-11-25`), which it installs through rustup on first use.
- Lean 4 `v4.36.0` through elan, with Mathlib `v4.36.0` (a dependency of the Aeneas Lean library).
- Python 3.11 standard library for the comparison script. GNU make.

## Rules every agent must follow

- Read `AGENTS.md` first. It is the law for this repo.
- No comments anywhere: not in Rust (including `///` and `//!`), TOML, Python, shell, Makefile or
  hand-written Lean. `tools/check_core.py` enforces this for Rust.
- Use the `Makefile`. `make check` is the full gate; `make fmt` fixes formatting.
- Use rustup's cargo (`export PATH=$HOME/.cargo/bin:$PATH`); the Homebrew cargo ignores the pin.
- Do not write tests for scripts under `tools/`.
- Do not touch `attic/` or `corpus/`.
- Suppress a lint only with `#[expect(lint, reason = "...")]`, and only when this plan says so.
- No `sorry`, no new `axiom`, no `omega` in hand-written Lean.
- If a step fails in a way this plan does not cover, stop and report. Do not weaken a theorem,
  delete a test or relax a check to get past it.

## Batches

Batches run in order; each depends on the one before it. `/ship-it` runs the project's full
quality gate (`make check`) on the branch right before it merges; tasks only run the targeted
command they name.

| Batch | Model | What | Files |
|---|---|---|---|
| 1 | sonnet | Tokenizer slice in Rust | `Cargo.toml`, `crates/seedbed_python/src/**` |
| 2 | sonnet | Comparison with CPython `tokenize` | `crates/seedbed_python/examples/**`, `crates/seedbed_python/resources/**`, `tools/diff_tokens.py`, `Makefile`, `AGENTS.md` |
| 3 | opus | Install the verification toolchain, translate to Lean | `tools/install_aeneas.sh`, `Makefile`, `.gitignore`, `lean/**`, `AGENTS.md` |
| 4 | opus | Proofs about the byte scanners | `lean/Proofs/Cursor.lean`, `lean/lakefile.lean` |
| 5 | opus | Proofs about `tokenize`, results written up | `lean/Proofs/Spec.lean`, `lean/Proofs/Tokenize.lean`, `lean/lakefile.lean`, `AGENTS.md` |

The code in batches 1 and 2 was compiled and run against the repo's lint configuration before
this plan was written: 13 tests pass, `make check` passes, and the 5 fixtures match CPython.
Nothing in batches 3 to 5 has been run, because the toolchain is not installed yet. Those batches
give exact targets and known facts, and leave the Lean details to the agent.

---

## Batch 1: tokenizer slice in Rust (model: sonnet)

What the slice accepts: ASCII names, decimal integers, `( ) [ ] { } : , . + - * / = ==`, `#`
comments, `\n`, `\r\n` and `\r` line ends, spaces between tokens, and indentation made of spaces.
Everything else is an error value: any other byte, a tab in indentation, a dedent to a width that
was never opened, an unmatched closing bracket, an unclosed bracket at the end.

Design, as fixed by `AGENTS.md`: `tokenize` produces the whole token list; a token is a kind and
a byte range and never text; whitespace is the gap between ranges; failures are values.

### Task 1.1: allow two documentation lints

The repo bans comments, so clippy's "document your errors" lints can never be satisfied.

Modify `Cargo.toml`: directly under the line `module_name_repetitions = "allow"` add

```toml
missing_errors_doc = "allow"
missing_panics_doc = "allow"
```

Prove it: `grep -c 'missing_errors_doc\|missing_panics_doc' Cargo.toml` prints `2`.

### Task 1.2: the data types

Create `crates/seedbed_python/src/text.rs`:

````rust
#[derive(Clone, Copy)]
pub struct TextRange {
    pub start: usize,
    pub end: usize,
}
````

Create `crates/seedbed_python/src/token.rs`:

````rust
use crate::text::TextRange;

#[derive(Clone, Copy)]
pub enum TokenKind {
    EndOfFile,
    Newline,
    NonLogicalNewline,
    Indent,
    Dedent,
    Comment,
    Name,
    Number,
    Lpar,
    Rpar,
    Lsqb,
    Rsqb,
    Lbrace,
    Rbrace,
    Colon,
    Comma,
    Dot,
    Plus,
    Minus,
    Star,
    Slash,
    Equal,
    EqEqual,
}

impl TokenKind {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::EndOfFile => "EndOfFile",
            Self::Newline => "Newline",
            Self::NonLogicalNewline => "NonLogicalNewline",
            Self::Indent => "Indent",
            Self::Dedent => "Dedent",
            Self::Comment => "Comment",
            Self::Name => "Name",
            Self::Number => "Number",
            Self::Lpar => "Lpar",
            Self::Rpar => "Rpar",
            Self::Lsqb => "Lsqb",
            Self::Rsqb => "Rsqb",
            Self::Lbrace => "Lbrace",
            Self::Rbrace => "Rbrace",
            Self::Colon => "Colon",
            Self::Comma => "Comma",
            Self::Dot => "Dot",
            Self::Plus => "Plus",
            Self::Minus => "Minus",
            Self::Star => "Star",
            Self::Slash => "Slash",
            Self::Equal => "Equal",
            Self::EqEqual => "EqEqual",
        }
    }
}

#[derive(Clone, Copy)]
pub struct Token {
    pub kind: TokenKind,
    pub range: TextRange,
}
````

Create `crates/seedbed_python/src/error.rs`:

````rust
#[derive(Clone, Copy)]
pub enum LexError {
    UnexpectedByte { offset: usize },
    TabInIndentation { offset: usize },
    InconsistentDedent { offset: usize },
    UnmatchedBracket { offset: usize },
    UnclosedBracket { offset: usize },
}
````

Replace the whole of `crates/seedbed_python/src/lib.rs` (currently the single line `#![no_std]`)
with the following, but leave out the two lines `mod lexer;` and `pub use lexer::tokenize;` until
task 1.3:

````rust
#![no_std]

extern crate alloc;

mod error;
mod lexer;
mod text;
mod token;

pub use error::LexError;
pub use lexer::tokenize;
pub use text::TextRange;
pub use token::{Token, TokenKind};
````

Prove it: `cargo build --locked -p seedbed_python` succeeds. Warnings about unused items are
expected at this point.

### Task 1.3: the byte scanners, test first

Add `mod lexer;` to `lib.rs` (after `mod error;`). Create `crates/seedbed_python/src/lexer.rs`
containing only the line `mod cursor;`. Create `crates/seedbed_python/src/lexer/cursor.rs`
containing only the tests:

````rust
#[cfg(test)]
mod tests {
    use super::{byte_at, scan_comment, scan_digits, scan_name, scan_spaces};

    #[test]
    fn byte_at_is_zero_past_the_end() {
        assert_eq!(byte_at(b"ab", 1), b'b');
        assert_eq!(byte_at(b"ab", 2), 0);
    }

    #[test]
    fn scanners_stop_at_the_first_other_byte() {
        assert_eq!(scan_name(b"ab_1 = 2", 0), 4);
        assert_eq!(scan_digits(b"123+4", 0), 3);
        assert_eq!(scan_spaces(b"   x", 0), 3);
        assert_eq!(scan_comment(b"# hi\nx", 0), 4);
    }

    #[test]
    fn scanners_stop_at_the_end_of_input() {
        assert_eq!(scan_name(b"abc", 1), 3);
        assert_eq!(scan_digits(b"7", 1), 1);
        assert_eq!(scan_spaces(b"  ", 0), 2);
        assert_eq!(scan_comment(b"# hi", 0), 4);
    }
}
````

Run `cargo test --locked -p seedbed_python --lib lexer::cursor`. Expected failure: it does not
compile, with `error[E0432]: unresolved imports` naming `byte_at`, `scan_comment`, `scan_digits`,
`scan_name` and `scan_spaces`.

Now put the implementation above the tests in the same file:

````rust
pub(crate) fn byte_at(source: &[u8], pos: usize) -> u8 {
    if pos < source.len() { source[pos] } else { 0 }
}

pub(crate) fn is_name_start(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'A'..=b'Z' | b'_')
}

pub(crate) fn is_digit(byte: u8) -> bool {
    byte.is_ascii_digit()
}

pub(crate) fn is_name_continue(byte: u8) -> bool {
    is_name_start(byte) || is_digit(byte)
}

pub(crate) fn is_line_end(byte: u8) -> bool {
    byte == b'\n' || byte == b'\r'
}

pub(crate) fn scan_name(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && is_name_continue(source[pos]) {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_digits(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && is_digit(source[pos]) {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_spaces(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && source[pos] == b' ' {
        pos += 1;
    }
    pos
}

pub(crate) fn scan_comment(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len() && !is_line_end(source[pos]) {
        pos += 1;
    }
    pos
}
````

Run the same command. Expected: `3 passed`.

`is_digit` uses `u8::is_ascii_digit` because clippy rejects the hand-written range check.

### Task 1.4: the tokenizer, test first

Add `pub use lexer::tokenize;` to `lib.rs` (after `pub use error::LexError;`). Replace
`crates/seedbed_python/src/lexer.rs` with `mod cursor;` followed by the tests:

````rust
#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::tokenize;
    use crate::error::LexError;

    fn lex(source: &str) -> String {
        match tokenize(source.as_bytes()) {
            Ok(tokens) => {
                let mut lines = Vec::new();
                for token in &tokens {
                    lines.push(format!(
                        "{} {}..{}\n",
                        token.kind.name(),
                        token.range.start,
                        token.range.end
                    ));
                }
                lines.concat()
            }
            Err(error) => failure(error),
        }
    }

    fn failure(error: LexError) -> String {
        match error {
            LexError::UnexpectedByte { offset } => format!("UnexpectedByte {offset}\n"),
            LexError::TabInIndentation { offset } => format!("TabInIndentation {offset}\n"),
            LexError::InconsistentDedent { offset } => format!("InconsistentDedent {offset}\n"),
            LexError::UnmatchedBracket { offset } => format!("UnmatchedBracket {offset}\n"),
            LexError::UnclosedBracket { offset } => format!("UnclosedBracket {offset}\n"),
        }
    }

    #[test]
    fn empty_source_is_only_end_of_file() {
        assert_eq!(lex(""), "EndOfFile 0..0\n");
    }

    #[test]
    fn names_numbers_and_operators() {
        assert_eq!(
            lex("x1 = 42 == y\n"),
            "Name 0..2\nEqual 3..4\nNumber 5..7\nEqEqual 8..10\nName 11..12\nNewline 12..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn missing_final_newline_still_ends_the_line() {
        assert_eq!(lex("x"), "Name 0..1\nNewline 1..1\nEndOfFile 1..1\n");
    }

    #[test]
    fn blank_and_comment_lines_are_not_logical_lines() {
        assert_eq!(
            lex("\n# c\nx # d\n"),
            "NonLogicalNewline 0..1\nComment 1..4\nNonLogicalNewline 4..5\nName 5..6\nComment 7..10\nNewline 10..11\nEndOfFile 11..11\n"
        );
    }

    #[test]
    fn carriage_return_line_feed_is_one_newline() {
        assert_eq!(
            lex("x\r\ny\r"),
            "Name 0..1\nNewline 1..3\nName 3..4\nNewline 4..5\nEndOfFile 5..5\n"
        );
    }

    #[test]
    fn newlines_inside_brackets_are_not_logical() {
        assert_eq!(
            lex("f(a,\n  b)\n"),
            "Name 0..1\nLpar 1..2\nName 2..3\nComma 3..4\nNonLogicalNewline 4..5\nName 7..8\nRpar 8..9\nNewline 9..10\nEndOfFile 10..10\n"
        );
    }

    #[test]
    fn indentation_opens_and_closes_blocks() {
        assert_eq!(
            lex("a:\n  b:\n    c\n  d\ne\n"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nColon 6..7\nNewline 7..8\nIndent 8..12\nName 12..13\nNewline 13..14\nDedent 16..16\nName 16..17\nNewline 17..18\nDedent 18..18\nName 18..19\nNewline 19..20\nEndOfFile 20..20\n"
        );
    }

    #[test]
    fn open_blocks_are_closed_at_the_end() {
        assert_eq!(
            lex("a:\n  b:\n    c"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nColon 6..7\nNewline 7..8\nIndent 8..12\nName 12..13\nNewline 13..13\nDedent 13..13\nDedent 13..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn blank_and_comment_lines_do_not_change_indentation() {
        assert_eq!(
            lex("a:\n  b\n\n# c\n  d\n"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nNewline 6..7\nNonLogicalNewline 7..8\nComment 8..11\nNonLogicalNewline 11..12\nName 14..15\nNewline 15..16\nDedent 16..16\nEndOfFile 16..16\n"
        );
    }

    #[test]
    fn errors_carry_the_offset() {
        assert_eq!(lex("x = $"), "UnexpectedByte 4\n");
        assert_eq!(lex("a:\n\tb\n"), "TabInIndentation 3\n");
        assert_eq!(lex("a:\n    b\n  c\n"), "InconsistentDedent 11\n");
        assert_eq!(lex("x)"), "UnmatchedBracket 1\n");
        assert_eq!(lex("f(x"), "UnclosedBracket 3\n");
    }
}
````

Run `cargo test --locked -p seedbed_python --lib lexer::tests`. Expected failure: it does not
compile, with `error[E0432]: unresolved import` for `super::tokenize` (and for `lexer::tokenize`
in `lib.rs`).

Now replace the first line (`mod cursor;`) with the implementation, keeping the tests below it:

````rust
mod cursor;

use alloc::vec::Vec;

use crate::error::LexError;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use cursor::{
    byte_at, is_digit, is_line_end, is_name_start, scan_comment, scan_digits, scan_name,
    scan_spaces,
};

struct Lexer {
    pos: usize,
    depth: usize,
    at_line_start: bool,
    line_has_token: bool,
    indent: usize,
    outer_indents: Vec<usize>,
    tokens: Vec<Token>,
}

pub fn tokenize(source: &[u8]) -> Result<Vec<Token>, LexError> {
    let mut lexer = Lexer {
        pos: 0,
        depth: 0,
        at_line_start: true,
        line_has_token: false,
        indent: 0,
        outer_indents: Vec::new(),
        tokens: Vec::new(),
    };
    while lexer.pos < source.len() {
        lexer = lex_step(source, lexer)?;
    }
    finish(source, lexer)
}

fn push(mut lexer: Lexer, kind: TokenKind, start: usize, end: usize) -> Lexer {
    lexer.tokens.push(Token {
        kind,
        range: TextRange { start, end },
    });
    lexer
}

fn emit(lexer: Lexer, kind: TokenKind, end: usize) -> Lexer {
    let start = lexer.pos;
    let mut lexer = push(lexer, kind, start, end);
    lexer.pos = end;
    lexer.line_has_token = true;
    lexer
}

fn lex_step(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let mut lexer = if lexer.at_line_start && lexer.depth == 0 {
        lex_line_start(source, lexer)?
    } else {
        lexer
    };
    lexer.at_line_start = false;
    lexer.pos = scan_spaces(source, lexer.pos);
    if lexer.pos < source.len() {
        lex_token(source, lexer)
    } else {
        Ok(lexer)
    }
}

fn lex_line_start(source: &[u8], mut lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    let end = scan_spaces(source, start);
    let next = byte_at(source, end);
    if end >= source.len() || is_line_end(next) || next == b'#' {
        return Ok(lexer);
    }
    if next == b'\t' {
        return Err(LexError::TabInIndentation { offset: end });
    }
    let width = end - start;
    lexer.pos = end;
    if width > lexer.indent {
        lexer.outer_indents.push(lexer.indent);
        lexer.indent = width;
        return Ok(push(lexer, TokenKind::Indent, start, end));
    }
    lex_dedents(lexer, width, end)
}

fn lex_dedents(mut lexer: Lexer, width: usize, at: usize) -> Result<Lexer, LexError> {
    while lexer.indent > width {
        lexer.indent = lexer.outer_indents.pop().unwrap_or(0);
        lexer = push(lexer, TokenKind::Dedent, at, at);
    }
    if lexer.indent == width {
        Ok(lexer)
    } else {
        Err(LexError::InconsistentDedent { offset: at })
    }
}

fn lex_token(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    let byte = source[start];
    if is_name_start(byte) {
        return Ok(emit(lexer, TokenKind::Name, scan_name(source, start + 1)));
    }
    if is_digit(byte) {
        return Ok(emit(
            lexer,
            TokenKind::Number,
            scan_digits(source, start + 1),
        ));
    }
    if byte == b'#' {
        return Ok(lex_comment(source, lexer));
    }
    if is_line_end(byte) {
        return Ok(lex_newline(source, lexer));
    }
    lex_operator(source, lexer)
}

fn lex_comment(source: &[u8], lexer: Lexer) -> Lexer {
    let start = lexer.pos;
    let end = scan_comment(source, start + 1);
    let mut lexer = push(lexer, TokenKind::Comment, start, end);
    lexer.pos = end;
    lexer
}

fn lex_newline(source: &[u8], lexer: Lexer) -> Lexer {
    let start = lexer.pos;
    let end = if source[start] == b'\r' && byte_at(source, start + 1) == b'\n' {
        start + 2
    } else {
        start + 1
    };
    let kind = if lexer.depth == 0 && lexer.line_has_token {
        TokenKind::Newline
    } else {
        TokenKind::NonLogicalNewline
    };
    let mut lexer = push(lexer, kind, start, end);
    lexer.pos = end;
    lexer.at_line_start = true;
    lexer.line_has_token = false;
    lexer
}

fn lex_operator(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    match source[start] {
        b'(' => Ok(open(lexer, TokenKind::Lpar)),
        b'[' => Ok(open(lexer, TokenKind::Lsqb)),
        b'{' => Ok(open(lexer, TokenKind::Lbrace)),
        b')' => close(lexer, TokenKind::Rpar),
        b']' => close(lexer, TokenKind::Rsqb),
        b'}' => close(lexer, TokenKind::Rbrace),
        b':' => Ok(emit(lexer, TokenKind::Colon, start + 1)),
        b',' => Ok(emit(lexer, TokenKind::Comma, start + 1)),
        b'.' => Ok(emit(lexer, TokenKind::Dot, start + 1)),
        b'+' => Ok(emit(lexer, TokenKind::Plus, start + 1)),
        b'-' => Ok(emit(lexer, TokenKind::Minus, start + 1)),
        b'*' => Ok(emit(lexer, TokenKind::Star, start + 1)),
        b'/' => Ok(emit(lexer, TokenKind::Slash, start + 1)),
        b'=' if byte_at(source, start + 1) == b'=' => {
            Ok(emit(lexer, TokenKind::EqEqual, start + 2))
        }
        b'=' => Ok(emit(lexer, TokenKind::Equal, start + 1)),
        _ => Err(LexError::UnexpectedByte { offset: start }),
    }
}

fn open(mut lexer: Lexer, kind: TokenKind) -> Lexer {
    lexer.depth += 1;
    let end = lexer.pos + 1;
    emit(lexer, kind, end)
}

fn close(mut lexer: Lexer, kind: TokenKind) -> Result<Lexer, LexError> {
    if lexer.depth == 0 {
        return Err(LexError::UnmatchedBracket { offset: lexer.pos });
    }
    lexer.depth -= 1;
    let end = lexer.pos + 1;
    Ok(emit(lexer, kind, end))
}

fn finish(source: &[u8], lexer: Lexer) -> Result<Vec<Token>, LexError> {
    let end = source.len();
    if lexer.depth > 0 {
        return Err(LexError::UnclosedBracket { offset: end });
    }
    let lexer = if lexer.line_has_token {
        push(lexer, TokenKind::Newline, end, end)
    } else {
        lexer
    };
    let lexer = lex_dedents(lexer, 0, end)?;
    Ok(push(lexer, TokenKind::EndOfFile, end, end).tokens)
}
````

Run the same command. Expected: `10 passed`.

How it works, for whoever debugs it:

- `tokenize` loops while `pos < source.len()`. Each `lex_step` either moves `pos` forward or
  returns an error, so the loop ends.
- At the start of a line outside brackets, `lex_line_start` measures the leading spaces. A blank
  line or a comment-only line changes nothing. A wider line pushes the old width on
  `outer_indents` and emits `Indent` covering the spaces. A narrower line emits one empty `Dedent`
  per closed level, placed after the spaces.
- A line end is `Newline` only outside brackets and only if the line had a token other than a
  comment; otherwise it is `NonLogicalNewline`.
- `finish` adds an empty `Newline` if the last line had no line end, closes every open block with
  an empty `Dedent`, and adds `EndOfFile`.

### Task 1.5: format, lint, commit

Run `cargo fmt --all`, then `cargo clippy --locked -p seedbed_python --all-targets -- -D warnings`
and `python3 tools/check_core.py`. Both must print nothing and exit 0.

Commit: `git add Cargo.toml Cargo.lock crates/seedbed_python/src` with message
`Add a tokenizer for a slice of Python`.

---

## Batch 2: comparison with CPython (model: sonnet)

The oracle for token streams is Python's own `tokenize`. A small example binary prints our
tokens; a script prints CPython's for the same file in the same format and compares them.

### Task 2.1: fixtures

Create these five files exactly. Four end with one newline; `no_final_newline.py` has none.

`crates/seedbed_python/resources/tokens/blocks.py`:

````python
a:
    b = 1
    c:
        d = 2

        # deep comment
        e = 3
    f = 4
g = 5
````

`crates/seedbed_python/resources/tokens/brackets.py`:

````python
items = [
    1,
    2,
]
call(a, {b: c},
     (d))
````

`crates/seedbed_python/resources/tokens/comments.py`:

````python
# leading

x = 1  # trailing
    # indented comment
y = 2
````

`crates/seedbed_python/resources/tokens/flat.py`:

````python
x = 1
y = x + 2 * 3
z == y
value.attr = other / 4 - 5
````

`crates/seedbed_python/resources/tokens/no_final_newline.py` (no newline at the end of the file):

````python
a:
  b:
    c = 1
````

The slice is narrower than Python, so fixtures must stay inside it: no floats, no strings, no
operators made of two characters other than `==`, no tabs, and no comment on the last line of a
file that lacks a final newline.

### Task 2.2: the comparison script, failing first

Create `tools/diff_tokens.py`:

````python
from __future__ import annotations

import io
import subprocess
import sys
import tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "target" / "debug" / "examples" / "tokens"
FIXTURES = ROOT / "crates" / "seedbed_python" / "resources" / "tokens"
KINDS = {
    tokenize.NAME: "Name",
    tokenize.NUMBER: "Number",
    tokenize.NEWLINE: "Newline",
    tokenize.NL: "NonLogicalNewline",
    tokenize.INDENT: "Indent",
    tokenize.DEDENT: "Dedent",
    tokenize.COMMENT: "Comment",
    tokenize.ENDMARKER: "EndOfFile",
}
OPERATORS = {
    "(": "Lpar",
    ")": "Rpar",
    "[": "Lsqb",
    "]": "Rsqb",
    "{": "Lbrace",
    "}": "Rbrace",
    ":": "Colon",
    ",": "Comma",
    ".": "Dot",
    "+": "Plus",
    "-": "Minus",
    "*": "Star",
    "/": "Slash",
    "=": "Equal",
    "==": "EqEqual",
}


def line_starts(source: bytes) -> list[int]:
    starts = [0]
    for line in source.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    return starts


def offset(starts: list[int], position: tuple[int, int], size: int) -> int:
    row, column = position
    if row > len(starts):
        return size
    return min(starts[row - 1] + column, size)


def kind(token: tokenize.TokenInfo) -> str:
    if token.type == tokenize.OP:
        return OPERATORS.get(token.string, f"Operator({token.string})")
    return KINDS.get(token.type, tokenize.tok_name[token.type])


def expected(source: bytes) -> list[str]:
    starts = line_starts(source)
    rows = []
    for token in tokenize.tokenize(io.BytesIO(source).readline):
        if token.type == tokenize.ENCODING:
            continue
        start = offset(starts, token.start, len(source))
        end = offset(starts, token.end, len(source))
        rows.append(f"{kind(token)} {start} {end}")
    return rows


def actual(path: Path) -> list[str]:
    result = subprocess.run([BINARY, path], capture_output=True, text=True, check=False)
    return result.stdout.splitlines()


def differences(path: Path) -> list[str]:
    want = expected(path.read_bytes())
    have = actual(path)
    rows = []
    for index in range(max(len(want), len(have))):
        left = want[index] if index < len(want) else "<missing>"
        right = have[index] if index < len(have) else "<missing>"
        if left != right:
            rows.append(f"{path.relative_to(ROOT)}: token {index}: python `{left}`, seedbed `{right}`")
    return rows


def main() -> int:
    fixtures = sorted(FIXTURES.glob("*.py"))
    rows = [row for path in fixtures for row in differences(path)]
    for row in rows:
        print(row)
    if not rows:
        print(f"{len(fixtures)} fixtures match python tokenize")
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
````

Run `python3 tools/diff_tokens.py`. Expected failure: a traceback ending in `FileNotFoundError`
for `target/debug/examples/tokens`, because the binary does not exist yet.

### Task 2.3: the example binary

Create `crates/seedbed_python/examples/tokens.rs`:

````rust
use std::env;
use std::fs;
use std::process::ExitCode;

use seedbed_python::{LexError, tokenize};

fn offset(error: LexError) -> usize {
    match error {
        LexError::UnexpectedByte { offset }
        | LexError::TabInIndentation { offset }
        | LexError::InconsistentDedent { offset }
        | LexError::UnmatchedBracket { offset }
        | LexError::UnclosedBracket { offset } => offset,
    }
}

#[expect(clippy::print_stdout, reason = "this example exists to print tokens")]
fn main() -> ExitCode {
    let Some(path) = env::args().nth(1) else {
        return ExitCode::from(2);
    };
    let Ok(source) = fs::read(&path) else {
        return ExitCode::from(2);
    };
    match tokenize(&source) {
        Ok(tokens) => {
            for token in &tokens {
                println!(
                    "{} {} {}",
                    token.kind.name(),
                    token.range.start,
                    token.range.end
                );
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            println!("error {}", offset(error));
            ExitCode::FAILURE
        }
    }
}
````

Run `cargo build --locked -p seedbed_python --example tokens && python3 tools/diff_tokens.py`.
Expected: `5 fixtures match python tokenize`.

### Task 2.4: wire it into `make check`

Modify `Makefile`:

- In the `.PHONY` line, add `tokens` before `fmt`.
- Change `check: toolchain format clippy test core` to `check: toolchain format clippy test core tokens`.
- Add this target above `fmt:` (the recipe lines start with a tab):

```make
tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	python3 tools/diff_tokens.py
```

Prove it: `make tokens` prints `5 fixtures match python tokenize`.

### Task 2.5: document it

Modify `AGENTS.md`, section `## Commands`: in the sentence listing what `make check` runs, replace
"tests, and `tools/check_core.py`" with "tests, `tools/check_core.py`, and `make tokens`, which
compares our tokens with CPython's `tokenize` on the files in
`crates/seedbed_python/resources/tokens/`".

Prove it: `grep -c 'make tokens' AGENTS.md` prints `1`.

### Task 2.6: commit

Run `cargo fmt --all`. Commit: `git add crates/seedbed_python/examples
crates/seedbed_python/resources tools/diff_tokens.py Makefile AGENTS.md` with message
`Compare the tokenizer with CPython on fixtures`.

---

## Batch 3: toolchain and translation (model: opus)

Nothing here has been run. The facts below were read from the Charon and Aeneas repositories on
2026-12-11; where one turns out wrong, trust the tools and record the correction in `AGENTS.md`.

### Known facts

- Aeneas publishes nightly releases named `nightly-YYYY.MM.DD-<commit>`, with an asset
  `aeneas-macos-aarch64.tar.gz` that contains the `aeneas` binary, Charon, and the Lean library
  under `backends/`. The latest seen was `nightly-2026.12.11-0a8562f`. One Aeneas tag therefore
  pins Aeneas, Charon and the Lean library together.
- Charon runs as `charon cargo --preset=aeneas` inside the crate and writes
  `<crate_name>.llbc`; `--dest <DIR>` chooses the directory. It runs the build through
  `rustup run nightly-2026-11-25` and installs that toolchain itself if it is missing. `rustup`
  must be on `PATH`, and a Homebrew `cargo` earlier on `PATH` causes trouble.
- Aeneas runs as `aeneas -backend lean <file>.llbc -dest <DIR> -split-files`. Use
  `-loops-to-rec`: it turns each loop into a recursive Lean function, and the Aeneas docs
  recommend it for any project that writes proofs. `-split-files` produces `Types.lean` and
  `Funs.lean`, plus `*External_Template.lean` files if anything could not be translated.
- The Lean library is at `backends/lean` with `lean-toolchain` = `leanprover/lean4:v4.36.0` and a
  `lakefile.lean` that requires Mathlib `v4.36.0`. Run `lake exe cache get` before the first
  build so Mathlib is downloaded prebuilt instead of compiled.
- Aeneas supports: `while`, `loop` with `break`, `for i in 0..n`, early `return` in a single
  loop, `?` on `Result` with a custom error enum, `match` on integers, slice indexing and `len`,
  `Vec::new`, `push`, `len`, indexing, `#[derive(Clone, Copy)]`, and methods taking `&mut self`.
- Aeneas does not support `return` inside nested loops or `break`/`continue` to an outer loop.
- Not confirmed either way, and all used by batch 1: `#![no_std]` with `extern crate alloc`;
  range patterns inside `matches!`; `u8::is_ascii_digit`; `Vec::pop` with `Option::unwrap_or`;
  returning `&'static str` from `TokenKind::name`.

### Task 3.1: install elan

Run `brew install elan-init`, then `elan --version`. This installs to the user's machine, not
the repo. Do not set a default toolchain; the project's `lean-toolchain` file selects it.

### Task 3.2: install script for Aeneas

Add `.tools/`, `lean/.lake/` and `lean/llbc/` to `.gitignore`.

Create `tools/install_aeneas.sh` (make it executable):

```bash
#!/usr/bin/env bash
set -euo pipefail
tag="$1"
dest="$2"
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) asset="aeneas-macos-aarch64.tar.gz" ;;
    Linux-x86_64) asset="aeneas-linux-x86_64.tar.gz" ;;
    Linux-aarch64) asset="aeneas-linux-aarch64.tar.gz" ;;
    *) echo "no prebuilt Aeneas for this platform"; exit 1 ;;
esac
if [ -f "$dest/.tag" ] && [ "$(cat "$dest/.tag")" = "$tag" ]; then
    exit 0
fi
rm -rf "$dest"
mkdir -p "$dest"
curl -fsSL "https://github.com/AeneasVerif/aeneas/releases/download/$tag/$asset" | tar -xz -C "$dest"
echo "$tag" > "$dest/.tag"
```

In `Makefile` add near the top:

```make
AENEAS_TAG := nightly-2026.12.11-0a8562f
AENEAS := .tools/aeneas
```

and a target:

```make
tools:
	tools/install_aeneas.sh $(AENEAS_TAG) $(AENEAS)
```

Run `make tools`, then look inside `.tools/aeneas`. Find the `aeneas` and `charon` binaries and
the `backends/lean` folder, and fix the script (for example `--strip-components=1`) so that they
sit at `.tools/aeneas/aeneas`, `.tools/aeneas/charon` and `.tools/aeneas/backends/lean`. If that
tag has no macOS asset, use the newest earlier tag that has one and update `AENEAS_TAG`.

Prove it: `.tools/aeneas/aeneas -version` and `.tools/aeneas/charon version` both print a
version.

### Task 3.3: translate the crate

Add to `Makefile`:

```make
translate: tools
	cd crates/seedbed_python && ../../$(AENEAS)/charon cargo --preset=aeneas --dest ../../lean/llbc
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_python.llbc -dest lean/SeedbedPython -split-files -loops-to-rec
```

Run `make translate`. The first run downloads a Rust nightly. Expected result:
`lean/SeedbedPython/Types.lean` and `lean/SeedbedPython/Funs.lean`, containing a Lean definition
for every function in `lexer.rs` and `lexer/cursor.rs`.

If a construct does not translate, change the Rust, keep batch 1's tests and `make check`
passing, and note the change for task 3.6. Fallbacks, in order of preference:

| Construct | Fallback |
|---|---|
| `#![no_std]` | Keep it if at all possible. If Charon cannot handle it, remove it, remove the `no_std` requirement from `tools/check_core.py` (`check_crate`), and add a check there that non-test code in a verified crate only names `core::`, `alloc::`, `crate::`, `super::` and `self::` paths in `use` items. |
| `matches!` with ranges | Write the comparisons out and add `#[expect(clippy::manual_range_contains, reason = "Aeneas cannot translate range patterns")]`. |
| `is_ascii_digit` | `byte >= b'0' && byte <= b'9'` with `#[expect(clippy::manual_is_ascii_check, reason = "Aeneas has no model for is_ascii_digit")]`. |
| `Vec::pop` / `unwrap_or` | Keep a `levels: usize` count beside `outer_indents`, read the top with an index, and decrease the count instead of popping. |
| `TokenKind::name` | Leave it out of the translation with `--exclude crate::token::_::name` on the Charon command; it is not part of anything proved. |
| `*External_Template.lean` appears | Read which item it is for. Prefer changing the Rust so nothing is external. An external item needs a hand-written model, which is trusted and not proved: stop and report before adding one. |

Derived `Clone` and `Copy` may show up as extra instance definitions. If the generated file is
marked `noncomputable` or contains an `axiom` because of a derive, remove that derive and adjust
the Rust.

### Task 3.4: the Lean project

Create `lean/lean-toolchain` as a copy of `.tools/aeneas/backends/lean/lean-toolchain`.

Create `lean/lakefile.lean`:

```lean
import Lake
open Lake DSL

require aeneas from "../.tools/aeneas/backends/lean"

package «seedbed» {}

@[default_target] lean_lib SeedbedPython
```

Run `cd lean && lake exe cache get && lake build`. Expected: the generated files compile. Commit
`lean/lake-manifest.json`.

If the local path does not work as a Lake dependency, require it from git at the commit in the
tag instead:
`require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "<commit>" / "backends" / "lean"`.

### Task 3.5: make drift a failure

Add to `Makefile`:

```make
verify: translate
	git diff --exit-code -- lean/SeedbedPython
	! grep -rnE '\bsorry\b|^axiom\b' lean/Proofs lean/SeedbedPython
	cd lean && lake build --wfail
```

Create an empty folder marker so `grep` has something to read: `lean/Proofs/.gitkeep`.

Add `verify` to the `check:` prerequisites and to `.PHONY` (with `tools` and `translate`).

Prove it: `make verify` passes. Then change a constant in `lexer.rs` (for example `b' '` to
`b'_'` in `scan_spaces`), run `make verify`, and confirm that `git diff --exit-code` fails. Undo
the change.

Time `make verify` on a second run. If it takes more than about a minute, report it; do not
remove it from `make check`.

### Task 3.6: record what was learned

Modify `AGENTS.md`:

- `## Commands`: add `make verify` to the list of what `make check` runs, and one line each for
  `make tools` and `make translate`.
- `## How verification works`: say that the generated Lean under `lean/SeedbedPython/` is
  committed, must never be edited by hand, and is regenerated by `make translate`.
- `## Extra rules for verified crates`: for every rule whose stated reason is "Aeneas cannot
  translate it", say what was actually observed. Known corrections: Aeneas accepts a loop inside
  a loop as long as nothing jumps to the outer one, and `assert!` translates to a proof
  obligation. Those two rules stay as project choices; change their stated reason accordingly.
- Replace the `## Status` paragraph about the toolchain not being installed with the pinned
  versions (Aeneas tag, Charon's Rust nightly, Lean version) and every change task 3.3 forced.

### Task 3.7: commit

Commit: `git add .gitignore Makefile tools/install_aeneas.sh lean AGENTS.md` plus any Rust file
changed in task 3.3, with message `Translate the tokenizer to Lean with Charon and Aeneas`.

---

## Batch 4: proofs about the scanners (model: opus)

The four scanners are the simplest loops in the crate and the template for everything after.

### How proofs are written with this Aeneas version

- A translated function returns `Result α`. A specification is written
  `f x ⦃ r => post r ⦄` and means: the call returns a value, and the value satisfies `post`. It
  is total, so proving it proves both "never panics" and "terminates".
- The tactic that takes one step through a `do` block is `step` (older material calls it
  `progress`). `step as ⟨ x, h ⟩` names the result and its facts; `step*` repeats.
- A proved specification marked `@[step]` is used automatically by later `step` calls.
- Arithmetic side goals such as `i.val + 1 ≤ Usize.max` are closed by `scalar_tac`. Do not use
  `omega`.
- A loop translated with `-loops-to-rec` is a recursive function ending in `partial_fixpoint`.
  Its specification is proved by `unfold`, a case split on the loop condition, `step` on the
  body (which applies the theorem being proved to the recursive call), and a closing
  `termination_by <measure>` / `decreasing_by scalar_decr_tac`.
- Scalars are `U8`, `Usize`; `.val` gives the natural number. `Slice.len` is pure;
  `Slice.index_usize_spec` needs `i.val < v.length`. `Vec.push_spec` needs
  `v.val.length < Usize.max`.
- The closest worked example is `zero_loop_spec` in the Aeneas repository,
  `tests/lean/Tutorial/Solutions.lean`; read it and `documentation/proof-strategies.md` in
  `.tools/aeneas` or on GitHub before starting.

### Task 4.1: specifications

Create `lean/Proofs/Cursor.lean`, starting with `import Aeneas`, `import SeedbedPython.Funs`,
`open Aeneas Std Result` and `#setup_aeneas_simps`. Delete `lean/Proofs/.gitkeep`. Add
`@[default_target] lean_lib Proofs` to `lean/lakefile.lean`.

Prove these, with the names adjusted to what the generated file calls the functions:

```lean
@[step]
theorem byte_at_spec (source : Slice U8) (pos : Usize) :
  byte_at source pos ⦃ _ => True ⦄

@[step]
theorem scan_spaces_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_spaces source start ⦃ r =>
    start.val ≤ r.val ∧ r.val ≤ source.length ∧
    (∀ j, start.val ≤ j → (hj : j < r.val) → source.val[j]! = 32#u8) ∧
    (∀ (hr : r.val < source.length), source.val[r.val]! ≠ 32#u8) ⦄

@[step]
theorem scan_name_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_name source start ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄
```

and the same shape as `scan_name_spec` for `scan_digits` and `scan_comment`. The two extra
clauses on `scan_spaces` say that everything it skipped is a space and that it stopped at a
non-space; batch 5 needs both. The exact way to write "the byte at index j" may need to change
to whatever the Aeneas library's lemmas are stated with; keep the meaning.

Prove the small predicates (`is_name_start`, `is_digit`, `is_name_continue`, `is_line_end`)
total first, each as a `@[step]` theorem with postcondition `True`, so the loops can step over
them.

Prove it: `cd lean && lake build --wfail` succeeds, and
`grep -rnE '\bsorry\b|^axiom\b' lean/Proofs` prints nothing.

### Task 4.2: commit

Commit: `git add lean/Proofs lean/lakefile.lean` with message
`Prove the byte scanners total and in bounds`.

---

## Batch 5: proofs about `tokenize` (model: opus)

### Task 5.1: the specification, written by hand

Create `lean/Proofs/Spec.lean` defining, for a source `s : Slice U8` and a token list `ts`, with
names adjusted to the generated types:

- `InBounds s ts`: every token has `start ≤ end ≤ s.length`.
- `Ordered ts`: for neighbouring tokens `a`, `b`: `a.range.end ≤ b.range.start`.
- `EndsWithEndOfFile s ts`: `ts` is not empty and its last token has kind `EndOfFile` and range
  `s.length .. s.length`.
- `GapsAreSpaces s ts`: every byte of `s` before the first token, or between the end of one
  token and the start of the next, is a space.
- `WellFormed s ts`: the conjunction of the four.

`WellFormed` is what "lossless" means for this milestone: every byte of the source is inside
exactly one token or is a space between two tokens, so the source can be rebuilt from the tokens
and nothing was dropped.

### Task 5.2: the theorems

Create `lean/Proofs/Tokenize.lean` and prove:

```lean
theorem tokenize_total (source : Slice U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
  tokenize source ⦃ _ => True ⦄

theorem tokenize_well_formed (source : Slice U8)
    (hsize : 2 * source.length + 2 ≤ Usize.max) :
  tokenize source ⦃ r =>
    match r with
    | .Ok tokens => WellFormed source tokens.val
    | .Err _ => True ⦄
```

The size hypothesis is there because `Vec::push` fails when the vector is full, and the token
count is at most about twice the source length. It is the only hypothesis allowed. If a tighter
or looser bound is what the proof needs, use that bound and say so in task 5.3.

How to get there:

1. Write an invariant `Inv source lexer` over the lexer state:
   - `pos ≤ source.length`;
   - `depth ≤ pos`;
   - the token count plus the length of `outer_indents` is at most `2 * pos + 1`;
   - `InBounds`, `Ordered` and `GapsAreSpaces` hold for the tokens so far;
   - the last token so far ends at or before `pos`, and every byte between that end and `pos` is
     a space.
2. Prove a `@[step]` specification for each helper, smallest first: `push`, `emit`, `open`,
   `close`, `lex_comment`, `lex_newline`, `lex_operator`, `lex_token`, `lex_dedents`,
   `lex_line_start`, `lex_step`, `finish`. Each says: given `Inv`, the result is an error or a
   state that satisfies `Inv`, and where relevant `pos` strictly increased.
3. `lex_dedents` terminates because each turn removes one entry from `outer_indents` or, once it
   is empty, sets `indent` to 0. Use `outer_indents.length + (if indent > 0 then 1 else 0)` as
   the measure.
4. The main loop terminates because `lex_step` strictly increases `pos` whenever
   `pos < source.length`. Use `source.length - pos` as the measure.
5. `tokenize_total` then follows from `tokenize_well_formed`.

If a proof needs a fact the Rust does not make true, that is a finding: fix the Rust (keeping
`make check` passing and regenerating with `make translate`), not the theorem.

Prove it: `make verify` passes.

### Task 5.3: write up the results

Modify `AGENTS.md`, `## Status`: state exactly what is proved (the two theorem statements in
plain words, including the size hypothesis), and what is not: that the tokenizer agrees with
Python's lexical rules is only tested, by `make tokens`.

Add a short `## Proof cost` section with the numbers this milestone was run to learn: lines of
Rust in the verified crate, lines of generated Lean, lines of hand-written Lean, the time
`make verify` takes cold and warm, every place the Rust had to change for the toolchain or for a
proof, and which proof steps were hardest. Keep it to facts.

### Task 5.4: commit

Commit: `git add lean AGENTS.md` plus any regenerated or changed Rust, with message
`Prove the tokenizer total and well formed`.

---

## Out of scope

- Strings, f-strings, floats, keywords, multi-character operators, tabs, line continuation,
  non-ASCII source. They belong to the full-grammar plan.
- The parser and the tree.
- A proof that the tokenizer matches a Lean lexical specification of Python. Here it is only
  tested against CPython.
- CI on GitHub. `make check` runs locally and in the pre-commit hook.
- Compact `u32` offsets. Ranges are `usize` in this slice to keep casts out of the first proofs.

## What comes next

After this lands, the next plan is the whole grammar on the same pipeline: the full tokenizer
(strings, f-strings, numbers, keywords, all operators, tabs, continuation lines), the Lean
lexical specification, the tree definition generated from one file, the parser, the transcription
of CPython's `python.gram` into Lean with a reference interpreter, and the proof that the parser
agrees with it. The `## Proof cost` numbers from task 5.3 decide how that plan is sliced.
