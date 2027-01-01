# CSS selector validation

The [CSS Syntax parser](2026-12-29-css-syntax.md) preserves every byte
even in a malformed prelude. Selectors consume that same lexical language
in a separate validation pass. See the [coverage report](2026-12-31-css-selector-coverage.md)
for the status of each operation.

## Contract

Use the [22 January 2026 Selectors Level 4 draft](https://www.w3.org/TR/2026/WD-selectors-4-20260122/),
especially §§3, 4, 16 and 17 and Appendix B. Keep the column combinator
and user action syntax after pseudo-elements, both at risk in that draft.
Use [CSS Pseudo-Elements Level 4](https://www.w3.org/TR/2025/WD-css-pseudo-4-20250627/)
for the named pseudo-elements it defines. An inventory entry identifies a
grammar role. Context determines whether a particular occurrence is legal.
For example, the four legacy single-colon forms denote pseudo-elements.

Validate a complete selector list or relative selector list. Distinguish
standalone selectors from the nesting extension used in style rules.
Preserve the byte policy of the tokenizer. Ignore comments between tokens
but retain actual whitespace, including descendant combinators. Resolve
named namespaces against caller-supplied case-sensitive decoded prefixes.
An empty environment still permits empty and wildcard prefixes. Report
the first unhandled syntax error with a half-open source byte range.

The caller selects the appropriate prelude grammar. A keyframe rule can
have a percentage as its prelude. Applying selector validation to every
qualified rule would reject it. Property, descriptor and individual
at-rule grammars remain later layers. Matching document elements,
specificity, cascade and CSSOM serialization are separate operations.

## Reviewable checkpoints

1. Define the pseudo-class and pseudo-element spelling inventory. Prove
   exact lookup both by decoded name and by a bounded integer key.
2. Read the key from a raw name span with CSS escape decoding. Generate
   a sorted table from Lean, check its contents and prove Rust lookup.
3. Distinguish class, ID, type and universal selectors, namespace bars,
   attribute operators and modifiers. Test adjacency across comments,
   escaped names, literal whitespace and missing components.
4. Validate compounds, pseudo-compounds, combinators and nonempty lists.
   Separate leading relative combinators from ordinary list members.
5. Specify functional arguments, including direction and language,
   [An+B](https://www.w3.org/TR/2026/CRD-css-syntax-3-20261001/#the-anb-type),
   child-indexed filters, logical combinations and relative arguments.
   Track the restrictions on pseudo-elements and nested `:has()`.
6. Prove strict error propagation and forgiving recovery. Discard invalid
   members only at the right comma depth. A bad string, bad URL or
   mismatched closer can violate the surrounding component syntax even
   inside a discarded member.
7. Compose the translated token stream and validator. Use explicit
   storage for nested contexts. Prove termination, exact acceptance and
   rejection, diagnostic bounds and the storage assumptions.
8. Run acceptance and rejection pairs, malformed bytes, deep nesting and
   [Web Platform Tests](https://github.com/web-platform-tests/wpt/tree/a73a8223d4242eb6abe50ca9a6c7fd77fc3ca410/css/selectors/parsing).
   Record comparison scope and any differences from external tools.

Each Rust operation follows an independent Lean definition. Keep the
verified library dependency-free. Check the actual Charon and Aeneas
translation, register public theorems with CSS coverage and run the
normal workspace hook for each commit.
