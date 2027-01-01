# CSS Syntax Level 3

The target is a lossless, structurally checked stylesheet in a dependency-free
`no_std` Rust library. Each operation starts in `lean/Spec/CSS`. Prove the
Charon and Aeneas translation against that definition in `lean/Proofs/CSS`.
Keep generated files in `lean/SeedbedCSS`. Track evidence and remaining work
in the [coverage report](2026-12-29-css-coverage.md).

The eight checkpoints below are implemented. The coverage report lists
the proof statements, resource assumptions, reference differences and
measurements. Use `make verify-css` for focused verification and
`make check` for the workspace suite. The optional comparisons and
benchmarks use pinned test dependencies installed with `make css-tools`.
Grammar-specific validation remains separate.

## Input and scope

Use the [1 October 2026 CSS Syntax Level 3 draft](https://www.w3.org/TR/2026/CRD-css-syntax-3-20261001/),
including its non-ASCII identifier ranges. Input is a byte slice in UTF-8.
Transport encoding detection and legacy encodings belong upstream. Keep an
initial UTF-8 BOM, every comment and all whitespace as tokens. Recognize a
second BOM as ordinary input. Use half-open byte ranges in the original
slice even where the CSS input stream folds CRLF, CR and form feed to LF or
replaces NUL with U+FFFD. On a malformed UTF-8 sequence replace one byte at
a time, as in the Rattle experiments. Thus a truncated pair of bytes from a
three-byte scalar gives two replacements. This differs from the
[Encoding Standard decoder](https://encoding.spec.whatwg.org/#utf-8-decoder)
on truncated prefixes. Always preserve the original bytes.

Use the default tokenizer mode for stylesheets. The contextual Unicode
range mode belongs to descriptor parsing. Treat a quoted URL as a function,
leaving the last pre-quote whitespace code point for the next token.
Keep bad strings, bad URLs, unmatched closers and unfinished items. Close
open groups at EOF without inserting tokens.

## Checkpoints

1. Define CSS input and exact token streams. Prove scalar progress and the
   stream consequences of a progressing scanner, including reconstruction.
2. Introduce the verified Rust crate with its input reader, tests, generated
   translation, drift checks and Lean correspondence. Include CSS in the
   workspace checks and the default Lake build.
3. Specify and verify names, escapes, trivia, strings, URL recovery, numeric
   suffixes and punctuation in small families. Complete the dispatch proof
   and instantiate the stream theorems for the translated tokenizer.
4. Compare tokens, ranges and byte reconstruction with pinned CSSTools,
   experimental fixtures, adjacent pairs, prefixes and CSS Syntax web
   platform tests. Test invalid byte sequences directly.
5. Specify component values and their closures. Use a stack and flat
   postorder rows with a first-subtree index. Account for every leaf,
   including the single final EOF. Prove ordering and unique interpretation
   as recursive children without a fixed nesting limit. Prove that both
   the flat rows and the recursive tree reproduce the exact token list
   and reconstruct all original bytes.
6. Specify and verify at-rules, qualified rules and mixed block contents.
   Resolve nested selectors against declarations using top-level component
   boundaries. For example, `b:hover {}` forms a rule while braces in
   `--v:1 {} 2` stay in the value. Compare decoded custom property prefixes
   and trailing `!important` across trivia. Preserve empty values.
7. Prove exact whole-file construction, including recovery, and validate
   externally supplied rows. Reject crossing subtrees and misplaced EOF or
   roots. Prove every raw parse passes and checked parsing preserves it.
   Bound index arithmetic, vector growth and live stack usage explicitly.
   State the resource assumptions for the Rust allocator and machine sizes.
8. Compare complete trees and nesting with CSSTree and modern-normalize.
   Exercise malformed and deep inputs, including mutations of valid trees.
   Report release throughput and peak RSS for identical inputs, separating
   tokenization, raw parsing, validation and checked parsing. Record host,
   versions, repetitions, warmup, destruction and input sizes.

Each checkpoint includes its tests. Keep the Rattle experiments independent
and use external implementations only as test or benchmark references.
Translate and verify the exact candidate and review each staged diff before
committing with the repository hook.

## Tree checkpoints

1. Define a forest of postorder rows and its recursive interpretation.
   Prove uniqueness, re-encoding and equality of the token projections.
2. Verify row ranges against preceding boundaries. Verify the backwards
   walk over direct children and use it to check the file, with EOF and
   the stylesheet root in two fixed trailer rows. Prove agreement with
   the structural predicate for arbitrary tables.
3. Match delimiters and functions. Use component boundaries for lookahead
   when distinguishing nested rules, ordinary and custom declarations,
   and trailing priorities.
4. Verify row emission and a single stack of open groups, items, values
   and priorities. Prove that marking a branch, finishing it and recovering
   unfinished groups at EOF preserve completed forests and token order.
5. Connect the translated tokenizer, raw parser and validator. Prove
   whole-file acceptance, unique interpretation and reconstruction, then
   compare ranges, subtrees, recovery and performance.

## Row construction

1. Define the stack of marks and the postorder rows. Establish the
   invariants for marking, adding a token leaf and completing a branch.
2. Select a parser action from the token, enclosing branches and
   lookahead. Distinguish rule blocks from curly component values.
   Include a declaration after a nested rule and an exclamation mark
   inside a function in the parser fixtures.
3. Compose the primitive operations for one token. Check semicolon
   ownership, empty values, mismatched closers and trailing priority.
   Bound each step by counting both rows and pending marks.
4. Close remaining marks at EOF. Retain the single EOF token and the
   stylesheet root. Relate the complete construction to the independent
   token stream, recursive interpretation and structural checker.
5. Prove the Rust storage and parser operations against these definitions.
   Reuse stack slots after a close and track live depth separately from
   allocated capacity. Confirm deep inputs never require Rust recursion.

## Later grammar checks

The [Selectors Level 4 plan](2026-12-31-css-selectors.md) starts this layer
with its own input contract and coverage report.

Structural validity includes recovered files. Add separate passes over
component lists for Selectors, at-rule preludes and allowed bodies, then
property and descriptor grammars including contextual Unicode ranges.
Keep custom property substitution, cascade and computed values separate
from syntax. Each layer needs its own specification, acceptance and rejection
fixtures, diagnostics with byte ranges and proof against the translated code.
