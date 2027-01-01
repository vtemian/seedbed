# PHP 8.5.3 parser and proofs

The target is 64-bit PHP with short tags disabled. Source positions count bytes from zero
and exclude the end. Arbitrary bytes, including zero, can occur in HTML. The production
crate will use only core and alloc. See the [coverage report](2026-12-29-php-coverage.md).

## Checkpoints

1. Define the first complete files independently in Lean. Keep raw tokens, projected
   terminals and the tree distinct. Check both kinds of opening tag, implicit and explicit
   termination, operator grouping and an empty echo.
2. Introduce the verified Rust crate with tests, generated Lean and the byte access theorem.
   Include it in translation, drift checks and verification. Keep PHP specification imports
   independent and exclude PHP witnesses from Python coverage.
3. Prove the scanner implements the tag boundaries, HTML, whitespace and initial code tokens.
   Compose the scanner and parser proofs on the mixed files before extending the language.
4. Generate the complete production and terminal inventory from the pinned Zend grammar
   using Bison 3.8.2. Preserve notices, precedence, associativity, midrule actions and
   the artificial accept production. Track a witness and a refusal or near miss per alternative.
5. Extend lexical semantics first, then Rust and proofs, by category. Cover comments, names,
   variables, operators, numbers, casts, quoted text, interpolation, heredocs and nowdocs.
   Prove progress also for empty interpolation tokens that release a scanner mode.
6. Cover all expressions, statements, control flow, declarations, functions, closures,
   classes, traits, interfaces, enums, namespaces, attributes and types. Specify reduction
   checks, contextual token feedback, diagnostics and the opaque tail of `__halt_compiler`.
7. Check every fixture against both tokenizer modes. Compare complete trees against an
   independent reduction trace. Read PHPT sections and pinned projects as data only.
   Record exclusions, failures, coverage and first differences separately.
8. Measure compact storage, peak and retained memory, wall time including destruction,
   adversarial nesting and throughput on the same host and corpus across release builds.

## Contextual words and ampersands

1. Define the complete trivia pieces allowed in lookahead and prove that the set of
   active states recognizes exactly their concatenations. Include the two possible
   endings of a hash comment starting with a line break.
2. Specify selection across all matching prefixes. Keep the end of the lookahead
   separate from the token end for `enum` and ampersands. Verify the Rust transitions,
   longest match and early exit against these specifications.
3. Compose the result with names, property context and visibility suffixes. Compare
   both PHP modes, including cases where a longer match changes the token kind.
4. Measure repeated ambiguous prefixes in complete files. A linear search from each
   ampersand can still rescan a long shared suffix. Include repeated `&#` followed
   by a newline, another hash and another newline before a final variable.

## LR design

An explicit stack and postorder tree avoid native recursion. The research branch at
`a79abf7a9` suggests a rank of 40 times remaining tokens plus three times stack depth
plus a state height at most 36. Check every shift and reduction in Lean, including
empty reductions. Prove displaced lookups equal logical rows, distinguishing an explicit
error from default reduction 607. Certify the rows against grammar items, lookaheads,
goto closure and conflict policy. Show that each frame denotes the right symbol with
the exact yield, spans and ordered children, and prove the converse for legal derivations.
Keep the independent grammar and these obligations separate from the table generator.
Rattle provides research examples only.
