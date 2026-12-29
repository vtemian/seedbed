# Rust in Rattle

This experimental Rust 2024 front end targets x86-64 Linux with AVX2. Use trusted
inputs only. The library and drivers run in Rattle. They need no external parser,
Rust compiler, macro expander or package resolver at runtime.

## Build and test

[Bootstrap the pinned Rattle toolchain](../README.md#build). Use Python 3.10 or
later, Node 26.13.1 with Unicode 17, and rustup with Rust 1.96.0 installed.
From the repository root, run

```sh
make -C rattle/rust check
rattle/bazel-bin/rust/tokens crates/seedbed_cli/src/lib.rs
rattle/bazel-bin/rust/tree crates/seedbed_cli/src/lib.rs
```

For a separate Rattle checkout, set
`BAZEL_FLAGS="--override_module=rattle=/absolute/path/to/checkout/rattle"`.
The root `make check` runs the separate repository guardrails. The package check
rebuilds the O3 drivers with fallback disabled, tests the library, checks the
generated tables and compares fixtures with rustc. Regenerate the tables with
`python3 generate.py` and `node unicode.mjs` in this directory.

[The comparison](oracle.py) enables unstable compiler flags only for its rustc
subprocesses. It uses parse-only diagnostics for acceptance, a macro token
stream for significant token spans and the unexpanded AST for top-level item
kinds and spans. It converts character columns to UTF-8 bytes. To separate
reference generation from native checking, run `python3 oracle.py --reference`
on the compiler host and pipe its JSON to
`python3 oracle.py --stdin /path/to/tokens /path/to/tree` on x86-64.

## Interface

* `scan(source, offset)` reads one token. `tokenize(source)` keeps all bytes,
  including a leading BOM, shebang, whitespace and nested comments, and ends
  with one zero-width EOF. The driver prints `kind start end` for each token.
  [Token kinds](src/kind.rt) distinguish keywords, lifetimes, literal classes,
  documentation comments and compound punctuation.
* `parse(source)` returns a postorder arena or a diagnostic. Each row printed
  by `tree` is `kind start end first`. Offsets are half-open byte ranges.
  The subtree ending at row `i` occupies rows `first..=i`. Leaves use token
  kinds. [Syntax kinds](src/syntax.rt) start at 128. Ordinary trivia is
  omitted. Type arguments can split a shift operator into separate leaves.
* `check(nodes, size)` validates the arena bounds, root, EOF and binary operands.
  `parse_checked(source)` applies it to a successful parse. The tree driver uses
  this entry point. On rejection it prints `error code offset` and exits with
  status 1. Both drivers return 2 for missing or unreadable input.

Codes 1–5 cover unknown tokens, unterminated comments, numbers, quoted literals
and reserved spellings. Code 6 indicates exhaustion of the 256-level nesting
budget. Codes 7–13 cover expected tokens, identifiers, delimiters, items, types,
patterns and expressions. Code 0 indicates an internal tree check failure.
Lexical errors are reported before parsing begins.

## Coverage and limits

The parser handles modules, imports, attributes, macro token trees, data and
function declarations, traits and implementations, generics, types, patterns,
blocks, control flow, closures and precedence-based expressions. It leaves
macro bodies unexpanded and does no name resolution or type checking. It
targets common stable syntax. Edition switching, recovery, all context-specific
restrictions and exact rustc diagnostic parity are outside the current coverage.

AnTT checks [ASCII runs](specs/Ascii.antt), bounds on Unicode decoding and
table search, keyword and punctuation contracts, and the equivalence of
`check` with [the structural tree predicate](specs/Tree.antt). Every successful
`parse_checked` result satisfies that predicate. These proofs do not establish
full grammar equivalence with rustc or termination of the whole parser.
