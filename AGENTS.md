# seedbed

A single Rust binary that checks code rules and guardrails as fast as possible. Python only for now.

The foundation is our own Python tokenizer and parser, written in Rust and formally verified in
Lean. Everything else is built on top of it. We do not depend on ruff, tree-sitter or any other
parser.

## How verification works

`Rust → Charon → LLBC → Aeneas → Lean`. Charon extracts the crate from the Rust compiler, Aeneas
turns it into pure Lean functions, and we prove theorems about those functions. The proofs are about
the translated code, so the Rust in a verified crate must stay inside what Charon and Aeneas accept.

A crate is verified when its `Cargo.toml` has:

```toml
[package.metadata.seedbed]
verified = true
```

`crates/seedbed_syntax` (tokenizer and parser) is the only verified crate today.

## Commands

```sh
make check    # every check below; run it before you say a task is done
make fmt      # fix formatting
```

`make check` runs, in order: the pinned toolchain check, `cargo fmt --check`, clippy with warnings
denied, tests, and `tools/check_core.py`. The pre-commit hook runs the same target
(`git config core.hooksPath .githooks`).

The Makefile puts rustup's cargo first on `PATH`: only rustup honours `rust-toolchain.toml`.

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

- `#![no_std]`, no dependencies, no build script. Only `core` and `alloc`.
- No closures, no `Fn`/`FnMut`/`FnOnce`, no `dyn`. Dispatch with an enum and `match`.
- No loop inside a loop in one function. Move the inner loop into its own function. This also
  removes `return` from nested loops, which Aeneas cannot translate.
- No loop labels.
- No `assert!` or `debug_assert!` family. A failure is an error value; an invariant is a Lean lemma.
- No `macro_rules!`, no `async`.
- No `#[cfg(...)]` other than `#[cfg(test)]`.
- No imports inside functions.
- No `Cell`, `RefCell`, `Rc`, `Arc` or atomics (clippy `disallowed-types`).

Design consequences, not machine-checked:

- The core is a pure function from source bytes to tokens and a tree. Files, threads, caching and
  the command line live in other crates.
- Work on `&[u8]` with an index. Decode UTF-8 only where the grammar needs it.
- Prefer `while` with an index over iterator adaptors.
- Refer to tokens and nodes by typed index (`TokenId(u32)`, `NodeId(u32)`) into a `Vec`, not by
  reference or `Box` chains. Never pass a bare `usize` or `u32` as an id.
- Tokens carry kind, range and flags, never text. Names and literals are ranges into the source.
- Every byte of the input belongs to exactly one token or to the gap between two tokens, so the
  source can always be rebuilt. Comments are tokens.
- Valid Python only. There is no error recovery: the first error is returned as a value.
- Bound recursion with an explicit depth counter that fails with an error value.
- Indexing and integer arithmetic can still panic in Rust. Each such site is a proof obligation in
  Lean, so keep them few and obviously in range.

## Conventions borrowed from ruff's parser

- Token kinds follow CPython's `Grammar/Tokens` names: `Lpar`, `Rpar`, `Lsqb`, `Rsqb`, `Lbrace`.
- Lexer functions are `lex_<thing>`; parser functions are `parse_<grammar rule>`, named after the
  rule in CPython's `python.gram`.
- Parser primitives are `at`, `eat`, `expect`, `bump`, `peek`.
- `Newline` ends a logical line; `NonLogicalNewline` is a blank line or a newline inside brackets.
- `Indent` and `Dedent` are emitted one per call from an indentation stack that tracks columns and
  characters separately, so inconsistent tabs and spaces are an error.
- Soft keywords (`match`, `case`, `type`, `_`) are lexed as keywords and demoted to identifiers by
  the parser.

## Testing

- The oracle is CPython. Token streams are compared with `tokenize`, trees with `ast.dump`, on the
  standard library and on real projects.
- Each grammar construct has a small Python fixture, accepted or rejected, next to an expected
  output file. Never edit an expected file by hand: regenerate it and review the diff.
- A test belongs in an existing file when one covers the behaviour.

## Status

Not set up yet: Lean, Charon and Aeneas are not installed, so no proof has run. The Aeneas-driven
rules above come from its documented limits and must be confirmed against the real toolchain. When
they are confirmed or corrected, update `tools/check_core.py` and this file together.

`attic/` holds an earlier throwaway spike built on ruff and oxc. Do not build on it.
