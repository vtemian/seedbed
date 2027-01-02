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

The package check also runs `make -C rattle/rust boundaries` against the built
tree driver. [These comparisons](grammar.py) pair grammar examples with
near misses and exercise nine nesting shapes at, just beyond and more than
twice their former limits. The labels refer
to the [Reference inventory](../../crates/seedbed_rust/grammar/sources.tsv).
They identify the rule under test, without certifying a derivation.

The comparison reports each disagreement and fails if a compiler decision,
known difference or limit changes. When fixing a case, remove its expected
difference and keep the input. To require agreement on every case, run
`python3 rattle/rust/grammar.py --strict rattle/bazel-bin/rust/tree`.
Depth exhaustion is recorded separately and cannot satisfy an expected
syntax rejection.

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
  `parse_checked(source)` applies it to a successful parse and checks the placement
  of `let` expressions. The tree driver uses this entry point by default. Pass
  `--raw` after the path to inspect the tree before these checks.
  On rejection it prints `error code offset` and exits with
  status 1. Both drivers return 2 for missing or unreadable input.

Codes 1–5 cover unknown tokens, unterminated comments, numbers, quoted literals
and reserved spellings. Code 6 is reserved for the former nesting limit.
Codes 7–13 cover expected tokens, identifiers, delimiters, items, types,
patterns and expressions. Code 0 indicates a failed internal cursor or tree check.
Lexical errors are reported before parsing begins.

For every successful item parse, AnTT checks that the last node's kind
belongs to the current scope in [Tree.antt](specs/Tree.antt). Trait and
implementation bodies take functions, types, constants and macro calls.
External blocks take statics in place of constants. A macro definition and
an invocation share a node kind, so the parser checks definitions separately.
These cases follow the supported variants of rustc's [associated and foreign
items](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_ast/src/ast.rs#L4231-L4295).
At the parse-only stage, a type alias, constant or static may omit its
right-hand side. An equals sign still requires a type or expression.

Outer expression attributes belong to the operand's subtree, including its
byte range. The condition projection skips those leading attributes.
The [expression predicates](specs/Tree.antt) cover the tokens introducing
postfix operations after a cast and the two restrictions on an initializer
before `else`. Its root cannot be a lazy boolean operator and its final
significant byte cannot be a closing brace. Parentheses allow both forms.
See the pinned compiler's [cast check](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/parser/expr.rs#L780-L816)
and [initializer checks](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/parser/stmt.rs#L426-L464).

## Coverage and limits

The parser handles modules, imports, attributes, macro token trees, data and
function declarations, traits and implementations, generics, types, patterns,
blocks, control flow, closures and precedence-based expressions. It leaves
macro bodies unexpanded and does no name resolution or type checking. It
targets common stable syntax. Edition switching, recovery, all context-specific
restrictions and exact rustc diagnostic parity are outside the current coverage.

## Termination and correctness

AnTT checks the Rattle totality contracts on `scan`, `tokenize`, `parse` and
`parse_checked` for arbitrary byte slices. The [token stream](specs/Tokens.antt)
covers the input with contiguous nonempty spans followed by one empty EOF.
The parser checks lexical errors as it filters trivia. Each continuing grammar
loop advances the end byte, even when splitting a compound token leaves the
token index unchanged.

The [recursive measures](proofs/Invariants/Termination.antt) order calls by
the end byte of the last consumed token, the grammar phase at that byte
and a method rank. An expression can enter a block at the same byte.
Similarly, generic arguments can enter a type or block immediately after
the opening angle. These transitions advance from phase one to phase two.
At a later byte either phase is available again. Each successful call
restores its caller's frame. Calls before `enter` decrease the method rank.
Run `python3 termination.py` here to regenerate the ranks after changing the
call graph. AnTT checks each decrease against the actual code.
The [other measures](proofs/Invariants.antt) cover tokenization, filtering,
paths, macro groups, use trees and the final arena check.

Every successful `parse_checked` result satisfies the
[structural tree predicate](specs/Tree.antt). The totality contracts include
diagnostic returns and assume adequate machine stack and heap. Deep recursion
can exhaust the native stack. The comparison with rustc 1.96.0 tests Rust 2024
examples. Full grammar equivalence remains open.

## Token consumption

[Cursor.antt](specs/Cursor.antt) specifies parser operations on a flat token
stream. As in rustc's [lookahead](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/parser/mod.rs#L1135-L1165),
distance zero reads the current token and a look beyond the stream returns
EOF. The specification adds the distance using natural numbers, even when
that sum would overflow a machine word.

The Rattle contracts check the exact new parser state after consuming a
token, including the emitted leaf and its byte range. EOF emits a leaf
without moving the index. An optional mismatch leaves the state unchanged.
For a required token or identifier, the contracts characterize success
in both directions and give the diagnostic and unchanged state on failure.

[CompilerCursor.antt](specs/CompilerCursor.antt) models the visible token
sequence from [rustc's tree cursor](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_ast/src/tokenstream.rs#L908-L970).
A visible group emits its opening token and saves its closer and siblings.
A skipped delimiter emits neither boundary and still visits its children.
The model represents a cursor by its remaining trees and enclosing frames,
and normalizes EOF to the sentinel at the end of the source.

`compiler-start` relates the initial cursors when Rattle's token list is the
flattening of the supplied trees followed by that sentinel. `compiler-peek`
proves equality at every distance. `compiler-bump` preserves the relation
on each non-EOF token, and `compiler-eof` preserves it at EOF. These are
the operations used by Rattle's `look` and `bump` contracts. The proofs
assume a common token representation. Agreement of the two lexers, token
splitting, spans adjusted by rustc and recovery remain open.

## Token trees

[Delimiters.antt](specs/Delimiters.antt) specifies the successful delimiter
structure of [rustc's token tree reader](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/lexer/tokentrees.rs#L14-L97).
Each ordinary token becomes one leaf. An opening delimiter starts a nested
forest and the corresponding closing delimiter ends it. The empty suffix
represents EOF. A mismatched closer can trigger recovery in the compiler,
but that recovery emits an error and does not give a clean parse.

`Forest xs ys` consumes a prefix of `xs` leaving `ys`. The theorem `exact`
proves that a flat stack scan accepts exactly the streams with a complete
forest derivation. `sound` reconstructs a derivation and `complete` evaluates
it, each for an arbitrary stack of enclosing delimiters. The Rattle helper
`expected_close` checks its decision against the same delimiter symbols.

Run `make -C rattle/rust delimiters` with the drivers built, `antt` and
`antt-core` on PATH and `ANTT_STD` pointing to the pinned `antt/lib`.
The comparison uses unexpanded macro invocations. It checks both drivers,
rustc and AnTT proofs of acceptance or rejection on the projected tokens.
The theorem starts after lexing. The connection to the compiler source
and to Rattle's recursive group loop is tested on examples.

## Module declarations

[Modules.antt](specs/Modules.antt) models the clean module-only paths through
[`parse_crate_mod`, `parse_mod` and `parse_item_mod`](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/parser/item.rs#L30-L115).
The grouped grammar takes significant tokens with attributes and visibility
classified. The end of the outer input denotes EOF. The end of a nested
body denotes its closing brace. Each body starts
with its own inner attributes. A completed declaration resumes between
items, where an inner attribute or a stray semicolon is an error.

`sound` and `complete` relate the grouped reader to derivations at every
phase. The second reader, `scan`, takes flat tokens including individual
braces. The theorem `flat-exact` states that it accepts precisely the streams
that flatten from a valid grouped derivation. `reconstruct` recovers the
body and remaining siblings at every open scope. `consume` proves that a
derivation resumes at a valid continuation. No balance assumption is needed.

The Rattle contracts on `module_start` and `name` check the head and identifier
decisions for arbitrary continuations. After attributes and visibility,
`module_header` recognizes an optional `unsafe`, then `mod`, an identifier and
either a semicolon or an opening brace. Its two success theorems characterize
these alternatives by offsets in the original token list. `HeaderStep`
specifies the new cursor and emitted leaves, including the prefix consumed
before a failure.

[CompilerModule.antt](specs/CompilerModule.antt) reads the same prefix by
stepping a tree cursor. With aligned input, `decision` proves that its
required suffix test agrees in both directions with the indexed `Header`
predicate used by Rattle. Instantiate it with token 83 for a semicolon
or 80 for an opening brace. On either success, `consumed` proves that the
resulting cursors are still aligned.

Like `parse_mod`, Rattle's `items` consumes the terminator itself. On success
`Closed` ties the last emitted leaf and its range to that token. At EOF
the cursor stays on the sentinel. After a brace it points past the closer.
The raw parser proves `FileEnd`, which places the EOF leaf immediately
before the source root and makes their end positions agree. The checked
entry point additionally verifies those positions against the source size.
Correspondence for the intervening items and the projection from source
bytes remain open.

`make -C rattle/rust modules` uses the same tools as `delimiters`. It checks
acceptance on module examples, compares token and top-level item spans on
success and checks a derivation or refutation for each projected input.
The examples use doc comments and plain `pub` for attributes and visibility.
Agreement with rustc on these examples is a test of the model.

## Let expressions in conditions

[Conditions.antt](specs/Conditions.antt) models the Rust 2024 placement of
`let` in a subset of [rustc's condition visitor](https://github.com/rust-lang/rust/blob/ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96/compiler/rustc_parse/src/parser/expr.rs#L4238-L4446).
An `&&` passes permission to both operands. Parentheses, calls, `||` and the
right side of a binding forbid a direct `let`. A nested `if` starts a new
condition. The model omits recovery, patterns and diagnostic selection.

`run-emit` proves that a subtree leaves exactly one summary on top of the
incoming stack before processing the rest of the events. `postorder` proves
that this stack algorithm agrees with the top-down visitor for every modeled
expression, both inside and outside a condition.

The runtime walks the postorder arena with a stack of subtree indices that
still need a condition. An `&&` carries that requirement to its parent.
An `if`, `while` or match guard discharges it only immediately after the
condition keyword. Any other parent rejects it. Each row is pushed at most
once. AnTT checks the two decisions against `Conjunction` and `Condition`
in [Tree.antt](specs/Tree.antt).

With the tree driver built, put the pinned `antt` and `antt-core` binaries on
`PATH` and run `make -C rattle/rust conditions`. Set `ANTT_STD` to the checkout's
`antt/lib` for a separate installation. [The test](conditions.py) projects
raw tree rows into the model, compares the checked driver and model decisions
with rustc and rechecks the proofs with both kernels. The links between the
concrete arena traversal, model and rustc are tested on examples.
