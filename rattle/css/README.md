# CSS in Rattle

`seedbed_css` reads UTF-8 stylesheets on x86-64 Linux with AVX2. Use trusted
inputs only. The native tools have no JavaScript dependencies.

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
  `parse_checked(source)` returns the tree if this check succeeds. The tree
  tool uses this entry point and exits with status 1 if the check fails.
  Both tools exit with status 2 for missing or unreadable files.

The parser follows the generic [CSS Syntax](https://www.w3.org/TR/css-syntax-3/)
model. A block can mix declarations, nested rules and at-rules. For example,
in `a { b:hover {} --v: 1 {} 2; color: red !important }` the first braces
after `b:hover` form a rule block. The braces inside `--v` form a component
value. The final declaration has separate value and priority nodes.

Recovery preserves bad strings, bad URLs and incomplete rules. Open groups
close at EOF without adding synthetic tokens. A checked tree can contain
invalid CSS. Selectors and values retain their component syntax. The parser
does not validate selector, property or individual at-rule grammars.

## Verification and comparisons

AnTT checks termination, [token coverage through EOF](specs/Tokens.antt),
the parser's [root and EOF rows](specs/Tree.antt) and the equivalence of
`check` with the structural specification. Successful checked trees have
a [unique recursive interpretation](specs/Forest.antt). Agreement on CSS
token kinds and grammar decisions is tested empirically.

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
