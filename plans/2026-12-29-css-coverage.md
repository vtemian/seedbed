# CSS verification coverage

See the [scope and checkpoints](2026-12-29-css-syntax.md) for the edition,
byte policy, recovery decisions and later grammar layers.

| Operation | Lean specification | Rust | Proof | Tests |
| --- | --- | --- | --- | --- |
| Raw bytes and preprocessing | `Spec.CSS.readScalar` | `read_scalar` | `readScalar_none`, `readScalar_progress`, `input.read_scalar_spec` | Lean examples and Rust tests for newlines, NUL, malformed bytes, every scalar and all truncated scalar prefixes |
| Leading BOM as trivia, CDO and CDC | `Spec.CSS.initialBOM`, `markerToken` | `marker_token` | `markerToken_bom`, `markerToken_advances`, `marker_token_spec` | Every truncated prefix, second BOM, malformed bytes and near misses |
| Identifier lookahead | `Spec.CSS.Identifier` | `starts_identifier` | `peek_zero`, `peek_progress`, `startsIdentifier_live`, `starts_identifier_spec` | Hyphens, Unicode range boundaries, malformed sequences, escapes and EOF |
| Escaped code points | `Spec.CSS.readEscaped` | `read_escaped` | `hexTail_bounds`, `readEscaped_progress`, `hex_tail_loop_spec`, `read_escaped_spec` | Hex classification for every byte, limits, CRLF, surrogates, malformed input, EOF |
| Name, digit and whitespace runs | `Spec.CSS.RunPrefix`, `runEnd` | `run_end` | `runPoint_progress`, `runEnd_complete`, `runEnd_bounds`, `run_end_spec`, `run_end_longest` | Maximal runs, invalid escapes, Unicode, EOF |
| Punctuation, whitespace and delimiter fallback | `Spec.CSS.fallbackToken` | `fallback_token` | `punctuation_spec`, `fallback_token_spec`, `fallbackToken_advances`, `fallbackToken_eof` | All nine punctuation kinds, CRLF, nonbreaking space, NUL, malformed bytes and EOF |
| Block comments and EOF recovery | `Spec.CSS.commentToken` | `comment_token` | `commentEnd_first`, `commentToken_advances`, `comment_end_loop_spec`, `comment_token_spec` | Adjacent and unfinished comments, embedded openers, escapes, malformed bytes and EOF |
| Quoted strings and bad strings | `Spec.CSS.stringToken` | `string_token` | `stringTail_eof`, `stringTail_newline`, `stringToken_advances`, `string_tail_loop_spec`, `string_token_spec` | Both quotes, hex escapes, continuations, unescaped newlines, malformed bytes and trailing backslashes |
| Numeric prefix | `Spec.CSS.numberEnd` | `number_end` | `numberEnd_progress`, `number_end_spec` | Signs, fractions, complete and incomplete exponents, escaped and non-ASCII digits, malformed suffixes and EOF |
| Numbers, percentages and dimensions | `Spec.CSS.numericToken` | `numeric_token` | `identifierRun_progress`, `numericToken_advances`, `numeric_token_spec` | Units, escaped percent signs, empty units, non-ASCII and malformed bytes |
| Hashes and at-keywords | `Spec.CSS.prefixedToken` | `prefixed_token` | `prefixedToken_name`, `prefixedToken_advances`, `prefixed_token_spec` | Both hash flags, digits, hyphens, escapes, malformed bytes and unmatched prefixes |
| Decoded name comparison | `Spec.CSS.Spelling`, `nameMatches` | `name_matches` | `Spelling.length_le`, `nameMatches_exact`, `name_matches_loop_spec`, `name_matches_spec` | ASCII case folding, escaped letters, truncated spans, invalid escapes and malformed bytes |
| Unquoted URL body and recovery | `Spec.CSS.urlTail`, `unquotedUrl` | `unquoted_url` | `urlTail_bounds`, `urlTail_bad`, `urlTail_close`, `urlTail_eof`, `url_tail_loop_spec`, `unquoted_url_spec` | Trailing and internal whitespace, control characters, escapes, malformed bytes and EOF |
| Identifiers, functions and URLs | `Spec.CSS.identLike` | `ident_like` | `urlSpaces_exact`, `urlForm_advances`, `identLike_advances`, `ident_like_spec` | Escaped names and parentheses, quoted arguments after CRLF, bad URLs, malformed bytes and EOF |
| Token selection and recovery | `Spec.CSS.scan` | `scan` | `scan_advances`, `scan_eof_iff`, `scan_spec`, `scan_outcome` | Competing token families, malformed inputs, progress and EOF for every byte pair |
| Token stream | `Spec.CSS.Tokenization`, `tokenize` | `tokenize` | `tokenization_unique`, `Trace.ordered`, `Trace.covers`, `tokenize_spec`, `tokenize_exact`, `tokenize_lossless` | Reconstruction for every byte pair and every prefix of selected experimental inputs, exact recovery ranges and EOF |
| Postorder forests and recursive token projection | `Spec.CSS.Means`, `View.rows`, `View.tokens` | Flat `Row` storage, recursive view in Lean | `Means.unique`, `Means.encode`, `Means.full`, `Layout.forest` | Lean examples for the empty stylesheet and crossing subtrees |
| Body row kinds and ranges | `Spec.CSS.ValidBodyRow` | `valid_body_row` | `boundary_spec`, `shape_spec`, `valid_body_row_spec` | Byte gaps, bounds, trailer kinds, empty values and zero-width wrappers |
| Body prefix and subtree boundaries | `Spec.CSS.BodyPrefix` | `check_body` | `Layout.children`, `children_spec`, `check_body_spec` | Crossing intervals that pass local checks, invalid indices, wide and deep forests |
| Structural validation | `Spec.CSS.File` | `check` | `check_spec`, `File.interpret`, `File.trailer` | Empty and recovered files, duplicate and missing trailer rows, uncovered suffix, invalid ranges |
| Component boundaries | `Spec.CSS.componentEnds`, `componentEnd` | `component_links`, `component_end` | `componentEnd_bounds`, `Pairing.Represents.opening`, `plain`, `closing`, `component_links_spec`, `component_end_spec` | Mismatches, implicit closes, balanced groups, 4,096 unfinished groups and out-of-range queries |
| Trailing priority | `Spec.CSS.important` | `is_important` | `skip_trivia_spec`, `item_end_spec`, `is_important_spec` | Comments, escaped and mixed-case letters, bad names, extra suffixes, truncated inputs and out-of-range indices |
| Declaration head | `Spec.CSS.declarationHead` | `declaration_head` | `customPrefix_exact`, `declarationHead_colon`, `declaration_head_spec` | Escaped hyphens, CRLF, trivia, escaped colons, partial spans and nested selector prefixes |
| Nested rule or declaration | `Spec.CSS.classify` | `classify` | `firstBrace_step`, `classify_cases`, `classify_spec` | At-rules, custom declarations, pseudo-classes, whole and partial brace values, component jumps, unterminated groups and 4,096-token runs |
| Row construction | `Spec.CSS.Build` | `CssBuild` | `Built.beginMark`, `Built.leaf`, `Full.value`, `Ready.endMark`, `empty_spec`, `at_depth_spec`, `begin_mark_spec`, `leaf_spec`, `end_mark_spec` | A failed qualified rule, an empty value and 4,096 unfinished blocks |
| Component, rule and declaration decisions | `Spec.CSS.action`, `openGroup` | `action`, `open_group` | `component_close_spec`, `action_spec`, `open_group_spec` | Rust tests for mismatches, markers, semicolons, braces, value and priority candidates |
| Applying an action | `Spec.CSS.Build.act` | `CssBuild::act` | `Ready.act`, `tokens_act`, `count_act`, `act_close`, `act_mismatch`, `act_priority`, `finish_item_spec`, `shift_spec`, `act_spec`, `act_step` | Mismatches, semicolon ownership, nested rules and scoped priority |
| Parser token projection and byte reconstruction | `Spec.CSS.Tree` | `parse` | `Build.walk_trace`, `parse_tree`, `tree_unique`, `Tree.encode`, `parser.parse_lossless` | Selected leaf ranges and subtree boundaries |
| Whole-file construction and structural validity | `Spec.CSS.parse`, `Exact` | `parse` | `Build.closing_iff`, `Build.runs_iff`, `exact_unique`, `parse_properties`, `parser.parse_spec`, `parser.parse_exact`, `parser.parse_passes` | Empty input, unfinished rules, implicit closes and an empty value |
| Checked stylesheet | `Spec.CSS.Checked` | `parse_checked` | `checked_iff`, `checked_unique`, `parse_checked_spec`, `parse_checked_eq`, `parse_checked_lossless` | Every byte pair, fixture prefixes, malformed bytes, recovery across declarations and a crossing subtree mutation |

`Proofs.CSS.Read` relates the translated reader to CSS preprocessing at
every byte offset, including at and beyond EOF. Lean checks that the
multibyte decoder is definitionally equal to the existing verified
decoder before using its UTF-8 theorem. The CSS crate has no dependencies.
Run `make verify-css` for import checks, translation drift and the focused
Lean build. Only CSS specification modules, the shared character definition
and Lean toolchain modules may occur in CSS specification imports.
`Proofs.CSS.Coverage` fixes the required statements of the public Rust
operations and checks their defining modules and assumptions. It also checks
the assumptions in the progress, maximality and token stream theorems.

Identifier lookahead uses zero for EOF. CSS preprocessing replaces every
source NUL, so this sentinel cannot match a live scalar. A backslash at EOF
starts a valid escape. A backslash before a normalized newline does not.
The lookahead result precedes token selection. For example, `-->` passes
the identifier test but the tokenizer must give the CDC token priority.
`marker_token` recognizes both HTML comment markers at any byte boundary.
Only the exact bytes EF BB BF at offset zero yield a BOM token.

`read_escaped` starts immediately after a valid backslash. It consumes
one scalar or up to six hex digits with one optional CSS whitespace scalar.
At EOF it returns U+FFFD at the same offset. The backslash has already
advanced the caller. Six digits fit in 24 bits before scalar validation.

`fallback_token` applies after other token families decline. It consumes
one maximal whitespace run, one punctuation mark or one scalar as a
delimiter. On its own it treats even an identifier start as a delimiter.
At and beyond the source length it returns EOF at the source length.

Block comments keep both delimiters when closed. The first `*/` after
the opener ends the token, even after a backslash or another opener.
If there is no such pair, the token ends at EOF. Both delimiters are
ASCII byte pairs and cannot split a multibyte scalar.

An unescaped newline ends a bad string just before the newline. A
backslash followed by a newline consumes the full line break, including
both bytes of CRLF. EOF before a matching quote still yields a string
token through the last input byte. The token retains raw spelling only.

`number_end` gives the end of the numeric prefix before any unit or
percent sign. A fraction or exponent requires at least one following
ASCII digit. For `1e+`, the numeric prefix ends before the `e`.
`numeric_token` consumes the `e` as a dimension unit and leaves the plus
sign. A literal percent sign yields a percentage. An escaped percent sign
starts a unit. The original bytes retain sign, precision and exponent spelling.

After `#`, any nonempty name yields a hash. The ID flag requires an
identifier start. After `@`, the same identifier test determines whether
to consume the name at all. For example, `#12` gives one unrestricted hash
while `@12` leaves the prefix for the delimiter fallback.

`name_matches` compares a given name span with a lowercase ASCII keyword.
It decodes escapes and folds only ASCII uppercase letters. For example,
`U\72 l` spells `url`. The match must consume the entire span. An endpoint
inside an escape, including its optional whitespace, fails to match.

`unquoted_url` starts after the opening parenthesis and leading whitespace,
once the caller has ruled out a quoted argument. It consumes an unescaped
closing parenthesis or runs to EOF. Internal whitespace, forbidden characters
and invalid escapes make the token a bad URL. Recovery still consumes escaped
parentheses. Trailing whitespace and EOF alone keep the ordinary URL kind.

`ident_like` consumes the maximal name and checks for a literal opening
parenthesis. If the decoded name spells `url`, it examines the next
non-whitespace character. A quote yields a function token including all
but the last intervening whitespace character, as in CSS Syntax §4.3.4.
The Rattle experiment leaves the entire run outside that token. A final
CRLF stays together as one whitespace character. Any other argument
uses the unquoted URL scanner.

`Trace` requires each non-EOF token to equal the scanner result at the
previous boundary and to advance within the source. Its totality theorem
requires a proof of progress at every live byte. The translated `scan`
agrees with the specification at every offset, returning EOF exactly at
and beyond the source length. The progress proof now supplies existence
and uniqueness for the CSS token stream on every byte list.

`tokenize_exact` identifies the translated Rust vector with the unique
stream accepted by `Trace`. The comparison uses each token's kind and
half-open byte range. `tokenize_lossless` proves that ranges are ordered,
every byte belongs to exactly one token, the original bytes concatenate
back to the input, and only the final token is EOF. At most one non-EOF
token is pushed per input byte. The loop terminates by the decreasing
number of bytes left, including when a string or URL is malformed.

The translated vector proof requires `source.len() < usize::MAX` so
the final EOF fits in the element count. Aeneas models successful
allocation. Running Rust also requires the actual vector capacities,
including growth, to fit the platform allocation size limit and the
allocator to supply that storage. The scanner uses no recursive Rust
calls. No result here establishes agreement with external parsers or
validates a selector or property.

## Token comparisons

Run `make css-tools` with Node 26.13.1 and then `make css-tokens`.
This separate corpus comparison pins CSSTools 4.0.3 and modern-normalize
3.0.1. The workspace tests in `make check` need no CSS npm packages.
The comparator checks all 28 kinds, converts UTF-16 offsets to UTF-8 byte
ranges, and checks reconstruction on both streams. It keeps an initial
BOM as a separate token before calling CSSTools on the remaining text.
Malformed bytes are tested directly in Rust.

On ARM64 Spark, 1,551 inputs produced 21,638 tokens. All kinds and 21,636
spans matched. In `url(  'x')`, CSSTools leaves both spaces outside the
function token. Seedbed follows [§4.3.4](https://www.w3.org/TR/2026/CRD-css-syntax-3-20261001/#consume-ident-like-token)
and leaves only the last space. The test asserts both exact ranges for
each implementation and compares the remaining tokens directly.

Inputs include the experimental CSS fixtures, scalar prefixes of the
stylesheet, adjacent pairs, modern-normalize and CSS inputs from
[Web Platform Tests](https://github.com/web-platform-tests/wpt/tree/542a238f92a317d1c6bb0e4a172f8d75904b3435/css/css-syntax)
for `url-whitespace-consumption`, `cdc-vs-ident-tokens` and `escaped-eof`.
These comparisons cover tokenization only. CSSOM serialization, selector
validity and computed property values are outside this layer.

## Postorder trees

For a row at index `i`, the interval `[first, i)` contains its children
and their descendants. Byte offsets are separate from these row indices.
In a forest ending at `i + 1`, earlier siblings occupy the prefix before
`first`. The two shorter intervals determine the recursive view uniquely.
Re-encoding it recovers every row, including all subtree indices.
Collecting tokens in the recursive view gives exactly the same list as
reading leaf rows in order.

`valid_body_row` checks a single row before the final EOF and stylesheet
root. Its start must match the preceding boundary of its subtree. A leaf
has positive width and no children. A branch ends at its last child's
boundary. Only a value can be childless, in which case it must be empty
and follow some input bytes. A nonempty set of children must span bytes.
This rejects a zero-width block around an empty value, which the Rattle
checker permits.

`check_body` checks the rows before a given row index. For each new
parent, it walks backwards over complete child subtrees. Each jump
strictly decreases the index because the earlier rows already passed
validation. A jump past the parent's first row would cross a subtree
boundary. The proof relates reaching the boundary exactly to the
existence of a recursive forest for those children.

The walk needs no extra allocation. Each successful jump removes one
root from the current forest and each accepted row adds one. A failed
walk stops at the first crossing, so the total work is linear in the
number of rows inspected.

`check(rows, size)` accepts exactly the tables satisfying `File`. The
body must end at the supplied byte count, even for an empty stylesheet.
The only EOF leaf has range `[size, size)`. The only stylesheet root
comes last, covers the entire file and has the EOF leaf as its last
child. The table determines exactly one recursive stylesheet view.

The checker sees the byte count and rows. It cannot verify token
spellings or decide whether a recovered file is valid CSS. The Lean
parser produces structurally valid trees with the exact input tokens.
`parser.parse_passes` composes both Rust translations. Checking the
returned rows with the original byte count always gives true under
the parser's resource assumptions.

## Component boundaries

The specification processes tokens in order with a stack of pending
openers and expected closers. A function opens a parenthesized group.
A matched opener points just past its closer. An unmatched opener
points to the end of the token list. All other tokens, including
mismatched closers, point to the following index. Lean proves every
endpoint advances and stays within the list.

For example, in `f([)])` the first closing parenthesis leaves the
bracket open. The next two tokens close the bracket and function.
In `f([)]` the function stays open until EOF.

The representation proof relates this stack to a single table. Each
pending opener holds its parent's index or the list length if outermost.
Closing it replaces the parent index with a forward jump. Decoding the
table yields the specified boundaries after each of the three operations.

`component_links` builds the table in one pass with one `usize` per
token and no separate stack. Its translation proof covers arbitrary
token slices. `component_end` reads an endpoint by token index, returning
the list length for an out-of-range query. As for tokenization, the
vector must fit and allocation must succeed.

## Declaration lookahead

`is_important` checks a possible priority starting at a token index.
The delimiter must be a literal exclamation mark followed by a decoded
identifier spelling `important` with ASCII case ignored. Trivia may
separate the tokens or follow the name. The next significant token
must be a semicolon, closing brace or EOF. Reaching the end of the
slice also suffices. The specification uses the length of the longest
trivia prefix. Rust skips that prefix only after finding a bang, then
again after matching the word. The caller must choose the correct
component depth before asking about priority.

`declaration_head` looks for an identifier followed by a colon across
trivia. The result gives the colon's token index and whether the name
starts with two decoded hyphens. Both must fit entirely inside the name,
including any whitespace consumed by a hex escape. For example,
`-\2dx` starts with two hyphens, while the `a` in `-\2da` extends the
escape. The index is strictly after the identifier and within the slice.
A head alone leaves `b:hover{}` ambiguous until the caller checks the
surrounding block and the top-level components following the colon.

`classify` runs at the first significant token of an item. Use the
component table built from that same token slice. An at-keyword starts
an at-rule at either level. At stylesheet level a custom head starts an
invalid item and other heads start qualified rules. Inside a rule block,
custom heads start declarations. For other heads the classifier jumps
over component values up to the first brace block or item end. A brace
block makes this a nested qualified rule unless the block alone supplies
the entire value, ignoring trivia and a possible final priority. This
follows [CSS Syntax §§5.5.3–6](https://www.w3.org/TR/2026/CRD-css-syntax-3-20261001/#consume-qualified-rule)
before property or selector grammar checks.

The jump loop terminates even for an unrelated table. With matching
inputs, `firstBrace_step` proves that every nonterminal component
other than a brace advances the search to its specified endpoint.

## Row construction

Each open branch has a mark recording its kind, byte start and first
row index. The marks divide the emitted rows into completed forests.
Closing a branch turns the innermost forest into a subtree and adds it
to the enclosing forest. A qualified rule that finishes without a rule
block becomes an invalid item.

The Lean proofs separate three stages. `Built` allows newly opened
marks at the current cursor. Emitting a token that advances the cursor
gives `Full`, where every open branch spans bytes. `Ready` also permits
a single fresh value mark at a positive cursor, with no children yet.
Closing it immediately produces a legal empty value. Closing any mark
preserves the token projection and the sum of open marks and rows.
The proofs of these operations are independent of parser dispatch.

The action for a non-EOF token uses the two innermost open branches.
Component values recognize only their own closing delimiter. In a rule
block, a semicolon closes a declaration before the semicolon leaf, while
an at-rule includes the semicolon. A closing brace finishes any pending
item, adds its own leaf and closes both the rule block and its owner.
A priority row may begin only at a delimiter directly inside a value.
Use `Stylesheet` for missing ancestors when calling `action`. After
starting an item, use its kind as the top branch when calling
`open_group`. A brace opens a rule block in an at-rule, qualified rule
or invalid item. It opens a curly component elsewhere.

Lean proves each action on an advancing token restores `Ready`, appends
exactly that token to the projection and adds at most three to the sum
of open marks and emitted rows. An item and a group may start on the
same token. A mismatched closer inside a component adds just its leaf.

## Whole-file specification

`Exact` requires a token stream derived from the source, a run from
the empty state through that stream and a trailer after EOF recovery.
The `Runs` relation consumes one real token at each step. The final
singleton EOF triggers `Closing`, which removes one mark at a time.
Only the mark immediately outside a rule block receives credit for
that block. Thus `a{` retains its qualified rule while `a(` ends with
an invalid item around an implicitly closed function.

Lean proves equivalence between this relation and the executable
parser, with exactly one row table and one recursive tree per source.
Every result satisfies `File`. Its token projection equals `tokenize`
including EOF. The recursive tree re-encodes to the same rows and
reconstructs every byte. Total rows are bounded by three times the
source length plus two, including the EOF and stylesheet root.

Rust `parse` returns the postorder rows. Its stack uses the live prefix of
a reusable vector. A close lowers the depth and emits a row. The next
open can reuse that slot. The token vector and component table go out
of scope before the EOF loop closes any remaining marks. Neither loop
recurses on the Rust call stack.

`Proofs.CSS.Storage` interprets the live slots in reverse order, with
the innermost mark first. Each translated storage operation preserves
`Valid`. The depth fits in the slots vector. Its length, including
inactive slots, is bounded by the depth plus the number of emitted rows.
Reading past the live stack gives `Stylesheet`. Closing at zero depth
leaves the state unchanged. Appending a leaf or opening a mark needs
space for one more in the combined count. A close needs no increase.
The test with 4,096 opening braces exercises 8,192 live marks and the
exact row bound.

`act_spec` proves that all eight actions in Rust give the specified
rows and pending marks. It assumes valid storage, an in-range token
index and room for three more marks or rows in total. For a state
satisfying `Ready` and a token advancing from the current cursor,
`act_step` proves the new state satisfies `Ready` at the token end,
emits exactly that token and stays within the growth bound. Neither
proof assumes that the token or component table came from a scanner.

## Translated whole-file parser

`parser.parse_spec` proves termination and equality to `Spec.CSS.parse`
for every byte slice with `3 * source.len() + 2 ≤ usize::MAX` in
mathematical integers. The proof uses the actual translated tokenizer
and component table. The token loop follows the decreasing suffix of
the scanner derivation. At byte offset `p`, the combined count of marks
and rows is at most `3 * p`. The EOF loop decreases the length of the
pending list and preserves that count, leaving space for the two final
rows. The element bound covers index arithmetic. As with the scanner,
the byte capacities of the Rust vectors for tokens, links, marks and
rows, including growth, must fit the platform allocation size limit
and allocation must succeed.

`parser.parse_exact` characterizes the result by the token, action and
EOF closure derivations. `parser.parse_lossless` gives the structural
predicate, row bound, exact token projection, byte reconstruction and
unique recursive interpretation. The recursive tree reproduces the same
rows, tokens and bytes. These results include invalid and recovered CSS.

`parse_checked` runs the structural checker on the raw rows. `Checked`
allows failure only for a raw derivation violating the file predicate.
`checked_iff` and `parse_checked_eq` exclude that case. Under the same
resource assumptions, the result is always `Some` of the exact raw vector.
Tests compare raw and checked rows, match each leaf against the scanner
and reconstruct the bytes for all 65,536 byte pairs and every byte prefix
of five inputs. Recovery continues across a bad string and a bad URL
before an empty declaration value at EOF.

## Tree comparisons

After `make css-tools`, run `make css-trees`. This adds the 192 complete
stylesheets from the experimental generator and two recovery and nesting
probes to the token comparison. On ARM64 Spark, all 27,039 kinds and
27,037 spans matched CSSTools across 1,745 inputs. The same two quoted
URL spans differ. A separate stack walk verified all 36,513 postorder
rows across the 40 leaf and branch kinds. It checks subtree boundaries,
byte ranges, the EOF and root positions and the entire leaf projection
against the token stream used for reconstruction.

CSSTree 3.2.1 matched 1,175 projected nodes on 200 complete sheets,
including modern-normalize. The comparison enables positions, disables
rule prelude, at-rule prelude and value parsing and fails on recovery.
It compares stylesheet, at-rule, rule, block and declaration kinds,
byte ranges, first projected descendant indices and declaration priority.
CSSTree has no corresponding row for every lossless component.

Three probes run separately. With an invalid `bad;` item, CSSTree reports
a missing colon at byte 5 and retains a raw node at `[2, 6)`. Seedbed
retains an invalid item at `[2, 5)` and keeps the semicolon separate.
The remaining projection agrees. A separate assertion checks Seedbed's
function and bracket recovery. The projections also agree after a bad
string, a bad URL and an empty value at EOF. For `b:hover{}x:f(!important)` after a
custom property, CSSTree under these options gives a single declaration
at `[11, 35)`. Seedbed gives a nested rule at `[11, 20)` followed by a
declaration at `[20, 35)`. The test asserts both interpretations.

The Rust integration tests in `tests/syntax.rs` adapt four more
[CSS Syntax web platform tests](https://github.com/web-platform-tests/wpt/tree/542a238f92a317d1c6bb0e4a172f8d75904b3435/css/css-syntax).
They walk direct children by subtree index and compare their kinds
and exact source spans. `custom-property-rule-ambiguity` checks how
the same text consumes a following sibling inside a block but leaves
it intact at stylesheet level, including with a stray bracket.
`invalid-nested-rules` retains a malformed selector and the next rule.
`at-rule-in-declaration-list` checks that the declaration following a
block or semicolon survives. `var-with-blocks` distinguishes a whole
brace value from a partial one. These assertions end at generic syntax.
CSSOM may later discard invalid properties and selectors.

## Release measurements

On Linux, run `make css-tools`, then `make css-trees css-bench-build`.
This builds the locked release example and checks the input and result
counts once per mode without timing. Run `make css-bench` separately.
It uses the existing binary, so rebuild after source or toolchain changes.

Each operation takes the same 531,366 bytes. Join the 200 complete sheets
above with a newline after each and repeat the batch 33 times as one
stylesheet. Both tokenizers produced 201,005 tokens. The Rust tree has
259,119 rows. CSSTree reached the end at 527,340 UTF-16 units with the
same options as the complete tree comparison. Any recovery callback
fails the benchmark.

Run each mode in three fresh processes, rotating the order between rounds.
Each worker reads the input once, warms up twice and times seven calls.
The table gives median throughput in decimal MB/s with the full range
of 21 calls. Peak RSS is the median of the three process high-water marks
in MiB from Linux `/proc/self/status` (`VmHWM`). It includes loading,
input buffers, warmup and the runtime. No file I/O or serialization is
timed. Rust consumes bytes and drops each new vector inside the timer.
The checker alone reuses one prebuilt tree, whose construction counts
toward peak RSS. The raw and checked parsers both include tokenization.
Node starts with decoded strings and uses normal garbage collection.
CSSTools builds token objects and CSSTree builds a different, selective
tree. Compare the operations with those differences in mind.

| Operation | Default MB/s | Peak MiB | One CPU MB/s | Peak MiB |
| --- | ---: | ---: | ---: | ---: |
| Rust tokenize | 95.25 (91.04–191.66) | 6.76 | 166.19 (119.33–182.20) | 6.75 |
| CSSTools 4.0.3 | 16.52 (7.88–31.15) | 221.25 | 9.96 (2.46–25.78) | 246.30 |
| Rust parse | 90.60 (69.67–104.71) | 16.24 | 53.88 (36.43–76.37) | 16.24 |
| CSSTree 3.2.1 | 13.15 (8.23–21.87) | 177.59 | 7.85 (2.50–12.43) | 142.66 |
| Rust check | 319.63 (248.03–407.60) | 16.16 | 447.70 (203.90–921.99) | 16.15 |
| Rust parse_checked | 48.94 (37.78–67.67) | 16.24 | 38.70 (25.44–80.96) | 16.23 |

Spark, 31 December 2026, 20 ARM64 CPUs, Linux 6.17.0-1029-nvidia,
rustc 1.96.0 with fat LTO and one codegen unit, Node 26.13.1. Both
jobs ran in the exclusive Seedbed benchmark queue on a shared machine.
`css-aebc56-timing01` allowed CPUs 0–19 at one-minute load 15.87–16.12
at start and finish. `css-aebc56-timing02` ran `taskset -c 5 make css-bench`
at load 9.52–9.60. CPU 5 was the most idle of the CPUs with a reported
3.9 GHz maximum in a one-second sample. This also restricted Node's
helper threads. The spread and differing loads limit comparisons across
runs. Both used the same release binary and staged source tree
`94c694e9adeec50e5f51abec66ec937178bf359d` on `2b262b8c` before the
documentation update.
