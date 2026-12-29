# CSS in Rattle

`seedbed_css` reads stylesheets as bytes on x86-64 Linux with AVX2. It preserves
malformed CSS and invalid UTF-8. Use trusted inputs only. The native tools
have no JavaScript dependencies.

## Build

[Bootstrap Rattle](../README.md#build), then run these commands from the repository root.
Use Node 26.13.1 for the comparisons. Set
`BAZEL_FLAGS=--override_module=rattle=/path/to/checkout/rattle` if needed.

```sh
make -C rattle/css setup
make -C rattle/css check
make -C rattle/css corpus
make -C rattle/css bench
rattle/bazel-bin/css/tokens rattle/css/fixtures/style.css
rattle/bazel-bin/css/tree rattle/css/fixtures/style.css
```

## Library

- `tokenize(source)` returns raw tokens including whitespace, comments, a
  leading UTF-8 BOM if present and one EOF. The token tool prints the
  [kind](src/kind.rt), start and exclusive end in bytes. Slice the input
  to recover the original spelling, including escapes.
- `parse(source)` returns a flat postorder tree. Each row adds a fourth
  column, the zero-based index of the first row in its subtree. The final
  row covers the entire stylesheet. The token leaves reproduce the input.
- `check(nodes, size)` validates the tree layout and byte ranges.
  For every byte slice, `check(&parse(source), source.len())` returns `true`
  and `parse_checked(source)` returns `Some(parse(source))`. The tree tool
  uses this checked entry point. Both tools exit with status 2 for missing
  or unreadable files.

The parser follows the generic [CSS Syntax](https://www.w3.org/TR/css-syntax-3/)
model. A block can mix declarations, nested rules and at-rules. For example,
in `a { b:hover {} --v: 1 {} 2; color: red !important }` the first braces
after `b:hover` form a rule block. The braces inside `--v` form a component
value. The final declaration has separate value and priority nodes.

Recovery preserves bad strings, bad URLs and incomplete rules. Open groups
close at EOF without adding synthetic tokens. A checked tree can contain
invalid CSS. Selectors and values retain their component syntax. The parser
does not validate selector, property or individual at-rule grammars.

## Lossless reconstruction

Keep the original byte slice alongside the tokens or tree. Concatenate
`source[start..end]` for each token in order. For a tree, read the rows
with `kind < STYLESHEET` in postorder. This includes trivia and EOF and
skips enclosing nodes and empty values. EOF contributes zero bytes.

- [Rebuild.lossless](specs/Rebuild.antt) proves that concatenating the
  token slices gives the original bytes. After each scanner step the
  slices reconstruct exactly the prefix consumed so far.
- [Leaves.lossless](specs/Leaves.antt) proves that the tree projects to
  the exact token list, including every kind, start and end, and that
  its slices reconstruct the input. `Leaves.recursive` proves the same
  for the recursive tree. The Rattle contracts cover `tokenize`, `parse`
  and `parse_checked` for every byte slice, including invalid UTF-8.

## Verification and comparisons

AnTT checks termination and exact results against the library's operational
grammar. For every input byte slice and every proposed answer, each public
parser or tokenizer returns that answer if and only if its grammar derives it.

- [Tokenization.Exact](specs/Tokenization.antt) covers the entire stream.
  Each step applies the [lexical rules](specs/Scan.antt) at the preceding
  end offset. The result fixes every kind and byte range through the single
  EOF, including trivia, escapes, malformed input and fallback delimiters.
- [File.Exact](specs/File.antt) starts with that token derivation and fixes
  every postorder row, including its subtree index. [Lookahead](specs/Lookahead.antt)
  defines the declaration and nesting decisions. [Actions](specs/Actions.antt)
  derives the parser state after each token and each implicit close at EOF.
  Replaying these derivations proves uniqueness. Replay uses the input length
  for scanning, the token count for parsing and the remaining stack height
  for implicit closes. The grammar imposes no fixed nesting limit.
- [Shape.Exact](specs/Shape.antt) proves that the raw rows of `parse` have a
  unique recursive interpretation even before checking spans. The stylesheet
  is the only root and EOF is its last child. The proof tracks [open subtrees](specs/Segments.antt)
  across pushes, matching closers and EOF recovery.
- [Total.valid](specs/Total.antt) proves `Tree.File (File.parse s) (length s)`
  for every input `s`. [Scanner progress](specs/Progress.antt) gives a complete
  token derivation. Each parser step consumes a token and each implicit
  close removes a frame, so the raw parser always has a derivation.
- [Acceptance.accepted](specs/Acceptance.antt) proves that every raw derivation
  satisfies [Tree.File](specs/Tree.antt). [Marks](specs/Marks.antt) records
  the byte boundary and first row of each open subtree, including suspended
  parents. A newly opened group or item must gain a child when the next
  token is emitted. A declaration value may close empty. [Spans](specs/Spans.antt)
  combines these row checks with the recursive interpretation.
- The [Rattle proofs](proofs/Parser.antt) connect these results to the
  public contracts. The checker accepts the raw rows at the original size.
  The failure case of [Checked.Exact](specs/Checked.antt) is unreachable,
  so checked parsing preserves every row.

The proofs concern this generic syntax and recovery policy. Agreement with
external CSS implementations is tested separately.

`check` compares token kinds, UTF-8 boundaries and every token leaf with
CSSTools. On complete stylesheets it also compares rule, block and declaration
ranges, nesting and priority with CSSTree. `corpus` adds modern-normalize,
generated stylesheets, adjacent token pairs and every proper Unicode prefix
of the fixture. The [lockfile](package-lock.json) pins those test dependencies.

To split the checks across machines, run `node oracle.mjs fixtures --reference`
and `node oracle.mjs corpus --reference` in this folder after setup. Save
the outputs as `fixtures.json` and `corpus.json` and set `CSS_REFERENCE_DIR`
to their directory on the native host when running `make corpus`.

The benchmark accepts one path per line on stdin. It prints each file's byte,
token and node counts, then eight repetitions in nanoseconds for tokenization,
parsing, checking a prebuilt tree and checked parsing, in that order.
