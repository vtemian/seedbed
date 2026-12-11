# seedbed

A single Rust binary that checks code rules and guardrails as fast as possible. Python only for now.

The foundation is our own Python tokenizer and parser, written in Rust and formally verified in
Lean. Everything else is built on top of it. We do not depend on ruff, tree-sitter or any other
parser.

## How verification works

`Rust → Charon → LLBC → Aeneas → Lean`. Charon extracts the crate from the Rust compiler, Aeneas
turns it into pure Lean functions, and we prove theorems about those functions. The proofs are about
the translated code, so the Rust in a verified crate must stay inside what Charon and Aeneas accept.

The generated Lean under `lean/SeedbedPython/` (`Types.lean`, `Funs.lean`) is committed. Never edit
it by hand: change the Rust and run `make translate`. `make verify` fails when a fresh translation
changes a committed file, adds a file git does not track, or no longer produces a committed file. Hand-written proofs live in
`lean/Proofs/`.

A crate is verified when its `Cargo.toml` has:

```toml
[package.metadata.seedbed]
verified = true
```

`crates/seedbed_python` (tokenizer and parser) is the only verified crate today.

## Commands

```sh
make check    # every check below; run it before you say a task is done
make fmt      # fix formatting
make tools    # download the pinned Aeneas release (Aeneas, Charon, Lean library) into .tools/aeneas
make translate  # Rust to LLBC with Charon, LLBC to lean/SeedbedPython with Aeneas
```

`make check` runs, in order: the pinned toolchain check, `cargo fmt --check`, clippy with warnings
denied, tests, `tools/check_core.py`, `make grammar`, `make tokens`, which compares our tokens
with CPython's `tokenize` on the files in `crates/seedbed_python/resources/tokens/` and checks
that both seedbed and CPython (`tokenize` or `compile`) refuse every file in
`crates/seedbed_python/resources/tokens_reject/`, and `make verify`, which
retranslates the crate, fails if the generated Lean changed, if the word `sorry`, `axiom`, `admit`
or `native_decide` appears in `lean/Proofs` or `lean/SeedbedPython`, or if `omega`, `set_option` or
a comment appears in `lean/Proofs`, and builds the Lean project with warnings as errors. The pre-commit hook runs the same target
(`git config core.hooksPath .githooks`).

`make grammar` checks that every rule of `crates/seedbed_python/grammar/python.gram` reachable from
`file` (without the `invalid_*` rules) has a `parse_<rule>` function and a `parse_<rule>_spec`
theorem, or is listed in `pending_functions.txt` or `pending_proofs.txt` in the same folder. A rule
must leave a list when it is done, and `theorems.txt` names the top-level theorems that must stay.
The oracle is `python3.14`.

The Makefile puts rustup's cargo first on `PATH`: only rustup honours `rust-toolchain.toml`.

## Architecture

The shape follows ruff's hand-written lexer and parser and ty's data conventions, except in the
three places marked "differs from ruff", where a simpler design makes the proofs tractable.

### Pipeline

```text
source bytes -> tokenize -> token list -> parse -> tree
```

- Each stage is one module with one entry function, and a pure function of its input.
- `tokenize(source) -> Result<Tokens, LexError>` produces the whole token list before parsing
  starts. Differs from ruff, which lexes on demand and rewinds the lexer for lookahead. Here
  lookahead is reading `tokens[i + 1]`, and "the tokens rebuild the source" is a theorem about the
  tokenizer alone.
- `parse(source, tokens) -> Result<Tree, ParseError>` walks the token list by index and never
  calls back into the tokenizer.
- Valid Python only: the first error is returned as a value. Differs from ruff, which recovers
  from errors and re-lexes. There is no recovery context, no re-lexing and no partial tree.
- Files, threads, caching and the command line live in other crates, outside the verified core.

### Module layout of `seedbed_python`

```text
src/
  lib.rs                        entry functions, nothing else
  text.rs                       TextSize, TextRange
  token.rs                      TokenKind, TokenFlags, Token, Tokens
  lexer.rs                      tokenize and the per-token dispatch
  lexer/cursor.rs               position over &[u8], peeking, advancing
  lexer/indentation.rs          indentation stack, Indent and Dedent
  lexer/interpolated_string.rs  f-string and t-string context stack
  lexer/keywords.rs             keyword lookup
  tree.rs                       Tree, NodeId, node types
  parser.rs                     parse, Parser state, memo table, at, descend, seed growing, gathers
  parser/action.rs              node building, ported from CPython's action helpers
  parser/statement.rs           statements and blocks
  parser/expression.rs          expression rules, atoms, calls, comprehensions
  parser/pattern.rs             match patterns
  error.rs                      LexError, ParseError
```

A file is added when its part of the grammar is implemented, not before.

### Tokens

- A token is `kind`, `range` and `flags`, never text. Names, numbers and string contents are read
  from the source through the range when needed.
- Token kinds follow CPython's `Grammar/Tokens` names: `Lpar`, `Rpar`, `Lsqb`, `Rsqb`, `Lbrace`.
  `tools/diff_tokens.py` maps `token.EXACT_TOKEN_TYPES` to them.
- The longest operator wins: `**=` is one token, `....` is `Ellipsis` then `Dot`. `<>` is `Less`
  then `Greater`. A lone `!` is an error; `Exclamation` is kept for f-string replacement fields.
- `String`, `FstringStart`, `FstringMiddle`, `FstringEnd`, `TstringStart`, `TstringMiddle` and
  `TstringEnd` exist as kinds and are not lexed yet.
- Comments are tokens. Whitespace is the gap between two neighbouring token ranges. Every byte of
  the input belongs to exactly one token or one gap, so the source can always be rebuilt.
- `Newline` ends a logical line; `NonLogicalNewline` is a blank line or a newline inside brackets.
  The tokenizer decides between them from the bracket nesting depth.
- `Indent` and `Dedent` come from an indentation stack that tracks columns and characters
  separately, so inconsistent tabs and spaces are an error. Their ranges include the leading
  whitespace.
- f-strings are split into start, middle and end tokens with ordinary tokens for the expressions
  between them, driven by a stack of string contexts.
- Hard keywords are their own token kinds, `Kw` plus the capitalised word (`KwPass`, `KwFalse`),
  looked up in `lexer/keywords.rs` after the name is scanned; the four soft keywords (`match`,
  `case`, `type`, `_`) are `Name` tokens that the parser recognises by their source text, as
  CPython does.
- The parser sees only significant tokens; comments and non-logical newlines stay in the list for
  everything built on top.

### Parser

- One `parse_<rule>` function per rule of `python.gram`, alternatives tried in grammar order, in the
  manner of CPython's generated parser; the parser is hand-written and proved rule by rule.
- A node's range starts at its first token and ends at the end of the last significant token
  consumed, so trailing newlines are never part of a node.
- A position in the parser is a `usize` index into the significant tokens, a cursor like the
  lexer's byte index. Rules take it and return the index after the last token they consumed. It
  is never stored in the tree: nodes keep byte ranges.
- Every loop consumes at least one token per iteration, so the token index is the termination
  measure. Recursion is bounded by a depth budget, `MAX_DEPTH` in `parser.rs`, that fails with
  `TooDeep` as an error value. Every function on a recursion cycle of the call graph calls
  `descend`, or sits a constant number of frames below one that does.
- The parser state is passed as `&mut Parser` and a rule returns `Result<Option<Hit<T>>, _>`, so
  a frame holds no copy of the state.
- `parse` refuses a token list that is empty or does not end with `EndOfFile`. Then every rule
  is entered at a position below `memo.len()`: a rule only steps past a token it has checked,
  and no rule but `file` steps past `EndOfFile`.
- `MAX_DEPTH` is 832, measured so that `parse` fits in the smallest default stack, a 2 MiB
  spawned or `cargo test` thread, in a debug build, with more than half of it to spare. In
  debug, a level of plain parentheses costs 19 budget units and 20.6 KiB of stack (1111 bytes a
  unit); the costliest cycle is a binary operator around parentheses, `x | (x | (...))`, also
  19 units, 21.3 KiB a level (1146 bytes a unit). A level of `-`, `not`, `**` or a conditional
  expression costs 2 units and 1.44 to 1.92 KiB (736 to 984 bytes a unit). In release a
  parenthesized level costs 7.2 to 7.4 KiB (387 to 400 bytes a unit). The deepest accepted
  input needs at most 916 KiB of stack in debug and 308 KiB in release. So 42 nested
  parentheses are accepted, where CPython 3.14 accepts 200, and 404 nested unary operators. The
  tests in `parser.rs` run on default test threads; re-measure when a rule joins a cycle.

### Tree

- Nodes live in one flat `Vec` inside `Tree` and refer to each other by `NodeId(u32)`. Differs
  from ruff, which uses `Box` chains. An identifier is the `TextRange` of its `Name` token. Never
  pass a bare `usize` or `u32` as an id.
- Node kinds are enums of plain structs matched exhaustively. There are no visitor traits; a
  traversal is a plain function over the tree.
- Node types will be generated from CPython's `Python.asdl`; until then `tree.rs` holds, written
  by hand, only the kinds that written rules build. The same file will generate the Lean
  definitions, so the Rust tree and the specification cannot drift apart. Generated files are
  committed and `make check` fails when they are stale.

### Coding style inside the core

- Work on `&[u8]` with an index. Decode UTF-8 only where the grammar needs it.
- Prefer `while` with an index over iterator adaptors.
- Functions are named `lex_<thing>` in the lexer and `parse_<grammar rule>` in the parser.
- Indexing and integer arithmetic can still panic in Rust. Each such site is a proof obligation in
  Lean, so keep them few and obviously in range.

### Rules, later

Built on top of the verified core, following ty: each rule is one declaration (kebab-case name,
summary, default level) listed in a single registry, with a test that fails when a rule is
declared but not registered.

## Rules for every crate

Enforced by `Cargo.toml` `[workspace.lints]`, `clippy.toml` and `tools/check_core.py`.

- Take lints from the workspace: `[lints] workspace = true`.
- No `unsafe`. It is forbidden, not warned.
- No `unwrap`, `expect`, `panic!`, `unreachable!`, `todo!` or `unimplemented!` outside tests. Encode
  the constraint in a type or return an error value.
- No wildcard `_` arm when matching an enum. List the variants, so adding one is a compile error.
- No `as` casts. Use `From`, `TryFrom` or an explicit helper.
- No `impl Trait` in parameters, no float arithmetic.
- Suppress a lint only with `#[expect(lint, reason = "...")]`, never `#[allow]`. If the lint is about
  dead code, delete the code.
- No comments of any kind: no `//`, no `/* */`, no `///` or `//!` doc comments. Names, types and
  small functions carry the meaning. This applies to config files, scripts and the Makefile too.
- Narrow visibility by default: `pub(crate)` or `pub(super)` unless another crate needs the item.
- One `impl` block per type, next to the type.
- Modules use `lexer.rs` plus `lexer/cursor.rs`, never `lexer/mod.rs`.
- Tests live in a `#[cfg(test)] mod tests` at the bottom of the file or under `tests/`. Do not prefix
  test names with `test_`.
- No `print!`, `eprintln!` or `dbg!` in library code.
- Functions stay under 100 lines, 5 arguments and 4 levels of nesting.

Not enforced, still expected:

- Imports go at the top of the file.
- Prefer `match` and early returns over nested `if let`.
- Look for an existing helper before writing a new one. Check neighbouring files for the pattern.

## Extra rules for verified crates

Enforced by `tools/check_core.py` on non-test code.

- `#![no_std]`, no dependencies, no build script. Only `core` and `alloc`. Charon accepts
  `#![no_std]` with `extern crate alloc`.
- Call only standard library functions the Aeneas Lean library models. Any other call is emitted
  as an `axiom` in a `FunsExternal_Template.lean`, which `make verify` rejects. Observed:
  `u8::is_ascii_digit` and `Vec::pop` have no model; `matches!` with range patterns, slice `len`
  and indexing, `Vec::new`, `push`, `len` and indexing, `&'static str` returns, byte string
  literals passed as `&[u8]` (an `Array.to_slice` of the bytes) and `Option` of a tuple translate.
- No closures, no `Fn`/`FnMut`/`FnOnce`, no `dyn`. Dispatch with an enum and `match`.
- No loop inside a loop in one function. Move the inner loop into its own function. This is a
  project choice: Aeneas translates a loop inside a loop into two recursive functions as long as
  nothing jumps to the outer loop, but one loop per function keeps one invariant per proof.
- No loop labels. Observed: `break 'outer` fails with "Breaks to outer loops are not supported
  yet", Aeneas exits 1 and the function becomes an `axiom`.
- No `assert!` or `debug_assert!` family. This is a project choice: Aeneas translates `assert!` to
  `massert`, a proof obligation, but a failure should be an error value and an invariant a Lean
  lemma.
- No `macro_rules!`, no `async`.
- No `#[cfg(...)]` other than `#[cfg(test)]`.
- No imports inside functions.
- No `Cell`, `RefCell`, `Rc`, `Arc` or atomics (clippy `disallowed-types`).

## Testing

- The oracle is CPython. Token streams are compared with `tokenize`, trees with `ast.dump`, on the
  standard library and on real projects.
- Each grammar construct has a small Python fixture, accepted or rejected, next to an expected
  output file. Never edit an expected file by hand: regenerate it and review the diff.
- A test belongs in an existing file when one covers the behaviour.

## Status

Pinned toolchain for verification:

- Aeneas release `nightly-2026.12.11-0a8562f` (`AENEAS_TAG` in the `Makefile`), which bundles
  Charon `0.1.338` (`3f69bd9`) and the Aeneas Lean library. `make tools` installs a release asset
  only if its SHA-256 matches the line for `AENEAS_TAG` in `tools/aeneas.sha256`; bumping
  `AENEAS_TAG` means adding the new hashes there.
- Charon builds the crate with Rust `nightly-2026-11-25`, installed by rustup on first use.
- Lean `v4.36.0` through elan (`lean/lean-toolchain`), Mathlib `v4.36.0`.

The crate translates with no external functions and no `axiom`. Changes the toolchain forced on
the Rust:

- No variable may share a name with a module. Aeneas names definitions after their module path
  (`lexer.Lexer`, `lexer.push`), and Lean reads `lexer.push` as a field of a variable called
  `lexer`, so `Funs.lean` failed to compile. The `Lexer` value in `lexer.rs` is called `state`.
- `is_digit` uses `matches!(byte, b'0'..=b'9')` instead of `u8::is_ascii_digit`, which has no
  Lean model, with `#[expect(clippy::manual_is_ascii_check)]`.
- The indentation stack no longer uses `Vec::pop`, which has no Lean model. `Lexer.levels` counts
  the live entries of `outer_indents`: `save_indent` overwrites or pushes at `levels`,
  `restore_indent` reads `outer_indents[levels - 1]` and decreases `levels`. `levels` is the
  termination measure of the loop in `lex_dedents`: each iteration decreases it, or finds it at 0
  and sets `indent` to 0, which ends the loop.

When a rule above is confirmed or corrected against the toolchain, update `tools/check_core.py`
and this file together.

Proved, in `lean/Proofs` (no `sorry`, no new axiom; `#print axioms` on both theorems below lists
only `propext`, `Classical.choice` and `Quot.sound`):

- `tokenize_total`: for every source of `n` bytes with `2 * n + 2 ≤ Usize.max`, `tokenize`
  returns `Ok` or `Err`. It never panics: no integer overflow, no index out of bounds, no failed
  `Vec::push`, and every loop terminates. The size hypothesis is the only one: `Vec::push` fails
  when the vector is full, and the proof bounds the token count by `2 * n + 1`.
- `tokenize_well_formed`: under the same hypothesis, when `tokenize` returns `Ok tokens`, then
  `WellFormed source tokens` (`lean/Proofs/Spec.lean`): every token has
  `start ≤ end ≤ source.len()`; each token ends at or before the start of the next; the last
  token is `EndOfFile` with range `source.len()..source.len()`; and every byte before the first
  token or between two neighbouring tokens is a space (`0x20`). So every byte of the source is
  inside exactly one token or is a space in a gap, and the source can be rebuilt from the tokens.
- `lean/Proofs/Cursor.lean`: the byte scanners stay inside the source, and `scan_spaces` skips
  only spaces and stops at a byte that is not a space.
- `lean/Proofs/Keywords.lean`: the keyword lookup never panics on a name inside the source.
- `lean/Proofs/Operator.lean`: an operator is 1 to 3 bytes, and a byte it reads past the first is
  not the `0` that `byte_at` returns past the end, so the operator ends inside the source.

Not proved: that the tokens agree with Python's lexical rules (the token kinds, `Indent` and
`Dedent`, `Newline` against `NonLogicalNewline`, which inputs are errors). That is only tested,
by the unit tests and by `make tokens` against CPython. Nothing is proved about when `tokenize`
returns `Err`.

## Proof cost

- Rust in the verified crate `crates/seedbed_python/src`: 768 lines outside `#[cfg(test)]`
  modules, 1013 in total.
- Generated Lean: 1385 lines (`Funs.lean` 1221, `Types.lean` 164).
- Hand-written Lean: 1156 lines (`Proofs/Spec.lean` 27, `Proofs/Cursor.lean` 183,
  `Proofs/Keywords.lean` 118, `Proofs/Operator.lean` 138, `Proofs/Tokenize.lean` 690).
- `make verify` (retranslation with Charon and Aeneas, then `lake build --wfail`) on an Apple
  silicon Mac: 44 s cold, 6 s warm. Cold means after `rm -rf lean/.lake/build` only, with the
  Mathlib and Aeneas builds in `lean/.lake/packages` and the Charon cargo cache kept; warm means
  nothing changed since the last run.
- Changes the Rust needed: the three listed in Status above (a variable renamed from `lexer` to
  `state`, `is_digit` without `u8::is_ascii_digit`, the `levels` count instead of `Vec::pop`), all
  forced by the toolchain. The proofs needed no further change to the Rust.
- Hardest steps: the `lex_dedents` loop, where `levels + (1 if indent > 0)` is the measure and the
  token count bound needs two facts about the indentation stack that only hold together
  (`levels = 0` implies `indent = 0`, and `outer_indents[0] = 0` while `levels > 0`), so that a
  `Dedent` token never grows `tokens.len() + levels`; and `Ordered` and `GapsAreSpaces` over a
  pushed token, which are statements about neighbouring list indices.

`attic/` holds an earlier throwaway spike built on ruff and oxc. Do not build on it.
