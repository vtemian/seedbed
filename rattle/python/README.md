# Python in Rattle

This is the Python tokenizer, parser and checker written in Rattle.
The [overview](../README.md) lists the platform and trust assumptions.

## Build

[Bootstrap Rattle](../README.md#build) first.

Run `make -C rattle/python verify-native` from the repository root to check the
library, run the five test targets and verify a [separate caller](obligations/src/lib.rt)
against the published contracts. With Rattle already bootstrapped this target
needs only the Bazel workspace under `rattle/` and the Rattle toolchain. It
does not read Seedbed's Rust crates, Lean files or translated proof libraries.

The caller supplies arbitrary inputs to all eight entry points. Its
[tokenizer proofs](obligations/proofs/Lib.antt) establish that `tokenize`
and `tokenize_batched` return equal results for every input. For each
function and any proposed result, the caller proves that the function
returns that result if and only if it satisfies
[`TokenStream.Tokens`](specs/TokenStream.antt).

The specification selects the first invalid UTF-8 sequence or NUL before
checking the encoding declaration. For valid text with a supported encoding,
it emits a token for a leading byte order mark if present, then records
each lexer step starting after the mark or at byte zero.
Every successful step consumes at least one byte, so the byte length suffices
as a step budget. A run ends with the first lexical error or the endmarker
rules. The caller also checks exact tokens, ranges and implicit newlines
for examples including single identifiers and keywords.

The [operator proof](specs/OperatorToken.antt) uses three bytes of lookahead
to select the longest matching spelling. The [delimiter rules](specs/Delimiters.antt)
also track bracket depth and interpolation fields. For example, `:=` at
field level emits a colon and begins the format spec. Inside parentheses
it emits one assignment token spanning both bytes.
The [batch proof](proofs/Lib.antt) shows that the fast paths for brackets
and a single colon run outside interpolation and follow the same rules.
[Token stream examples](specs/StreamExamples.antt) give every token and
byte range for `if x( ):`, an unmatched bracket at byte 6 for `if x( ]`,
and an unclosed bracket at byte 5 for `if x(`.

The parser checks cover token entry requirements, module roots and file spans.
The checked paths also enforce the integer digit limit.
Every failure of the standalone `check` function is an
[`InvalidSyntax` error with a byte offset](specs/CheckResult.antt).
This holds for arbitrary tokens and trees. The separate caller proves
that any decimal token exceeding the digit limit forces rejection.
The [boundary examples](specs/CheckResultExamples.antt) cover runs
of 4,300 and 4,301 ones. All literal checks pass at the limit for these
tokens. Above the limit, `check` reports byte zero.

The [digit scan](specs/DigitSpan.antt) agrees with filtering the
[requested bytes](specs/ByteSpan.antt) for ASCII digits. Underscores
are allowed and add nothing to the count. The nonzero flag records
whether any digit is nonzero. A leading ASCII `0` exempts the token
from the limit. Missing bytes have value zero and fail the decimal
test. The proof covers arbitrary starting counts and flags.

The [integer token check](specs/DigitCheck.antt) reports the first
oversized number in token order. Filtering out comments, nonlogical
newlines and the byte order mark preserves the complete result.
On failure the proof identifies the first offending token in both
lists and ties the reported byte offset to its start.

[String prefixes in the checker](specs/CheckPrefix.antt) extend up to
the first single or double quote in the token range. The two flags
record the presence of `r` or `R` and `b` or `B` before that quote.
The proof includes arbitrary token ranges. Missing bytes read as zero,
and an inverted range gives an empty prefix at the starting position.

The [hexadecimal scan](specs/EscapeHex.antt) succeeds exactly when every
requested byte occurs before the end of the range and is a hex digit.
An empty scan always succeeds. For `\U`, the checker requires eight digits
and accepts values through `0010FFFF`. The examples cover that limit,
`00110000`, a non-hex digit and a range that ends one byte early.

The [Unicode name checker](specs/UnicodeEdges.antt) reads the 128 Rattle
pages in order. Each word stores five 25-bit transitions. The proof covers
the two array lookups, lane selection, ASCII case folding and the complete
walk from the initial state. A missing transition rejects the name immediately.
The examples include the alias `LF`, lowercase `lf` in a slice and a truncated
name. The Unicode 16 generation tests check the table contents separately.

The [escape checker](specs/EscapeDispatch.antt) requires two hex digits
after `\x` in both bytes and text. Only text checks `\u`, `\U` and `\N`.
For `\N{…}` it looks for the first closing brace and requires a nonempty,
recognized name. When the input ends before the specified range, jumping
to the end gives the same answer as reading the remaining bytes as zeros.
The step returns the end position for a final backslash or a starting
position at or beyond the end.

The [fast path](specs/EscapeRange.antt) succeeds exactly when the range
is in bounds, spans at least 32 bytes and contains no backslash. In this
case the recursive escape scan returns `Clean` for both text and bytes
for any number of steps. A shorter range always takes the ordinary scan.

The [ordinary scan](specs/EscapeWalk.antt) agrees with the recursive scan
for any budget of at least one step per remaining byte. Each successful
escape advances the position. A failure identifies the first invalid
escape reached by the scan. Its offset points at the backslash within the
requested range, and `scan_result` returns `InvalidSyntax` at that offset.

The [literal check](specs/LiteralEscapes.antt) skips raw strings. For
other strings it removes the opening and closing delimiters before the
scan. A triple delimiter requires three identical opening bytes and room
for six delimiter bytes in the range. If no content remains, the check
succeeds. The examples distinguish `B"\x"` from `BR"\x"` at a nonzero
starting offset and cover incomplete and inverted token ranges.

For [nested f-strings and t-strings](specs/EscapeNest.antt), the checker
keeps one raw flag per open string. The [stack proof](specs/ActiveStack.antt)
reads the active part of the buffer from the top down. Closing a string
restores the outer flag and leaves the buffer available for reuse. The
next opening can overwrite that slot. Text fragments in a raw string
skip escape checks. Other fragments report the exact error offset.

The [per-token proof](specs/EscapeToken.antt) connects `escape_token` to
that stack and the literal scanner. Opening and closing tokens change
the stack. A fragment uses the top flag, with an empty stack treated as
non-raw. A complete literal uses its own prefix even inside a raw string.
The proof gives the exact stack and result on every branch, including
the offset on failure. Trivia leaves the stack unchanged and succeeds.

The [token scan](specs/TokenScan.antt) relates a loop over raw tokens
to a scan over significant tokens. Its verdict proves success exactly
when the specified problem is absent. On failure it supplies a witness
to that problem and proves the error is a syntax error.

For checks that can fail at a token and always succeed at EOF, the
[indexed scan](specs/IndexedScan.antt) reconstructs the state before
each token by folding over its predecessors. The recursive scan reports
an error exactly when some index fails this test. It returns the offset
of the first such token in traversal order.

The [escape specification](specs/EscapeCheck.antt) starts with an empty
stack and indexes significant tokens. Its examples include a raw outer
string, an inner string and two invalid fragments. The earlier fragment
reports byte 7 even though the next one would report byte 3.

The [loop invariant](specs/EscapeTraversal.antt) connects `check_escapes`
to this specification. At every step the remaining significant tokens
and the active raw flags determine the same result as the entire scan.
The flag buffer holds at most one slot per token already visited. The
proof also covers starting at any index with a valid stack satisfying
this bound, including a buffer with inactive slots.

[Mixed literals](specs/MixedCheck.antt) are adjacent significant tokens
where one ends a string, the other starts one and exactly one is a bytes
literal. The `check_mixed_bytes` loop reports the start of the second
token of the first such pair. Comments and nonlogical newlines preserve
the preceding string boundary. A logical newline breaks the pair.

[Conversion checks](specs/ConversionCheck.antt) prove how each token
updates a pending `!`. The scan over significant tokens succeeds exactly
when each `!` has an adjacent, valid conversion name. A bad successor
reports its start. A missing successor reports the source length.
The [loop invariant](specs/CheckWalk.antt) proves that `check_conversions`
returns this exact result on the original token stream, including trivia.
The combined scan tracks mixed literals, conversions and escapes. Each
skipped token preserves the state of all three checks.
A separate [caller](obligations/src/lib.rt) proves that
`check` reports a mixed pair ahead of any conversion error. In the token
sequence for `!x b'' ''`, the conversion fails at byte 1 and the mixed
pair at byte 7. The result is `InvalidSyntax 7`. With no mixed pair,
`check` reports the exact conversion error if there is one.
If both checks pass, the first invalid escape determines the error.
For example, the tokens for `'\x'!x` contain a bad escape at byte 1 and
a bad conversion at byte 5. The conversion wins. With just the string
token, the result is `InvalidSyntax 1`.
The [examples](specs/ConversionCheckExamples.antt) cover Unicode aliases,
truncated names, comments and explicit end-of-file tokens.

The [literal checks](specs/CheckWalk.antt) succeed exactly when the
significant tokens have no mixed pair, conversion error, invalid escape
or oversized integer. On failure, `check` reports the exact error from
the first failing check in that order. When the digit limit decides the
result, the caller identifies the first offending token in both the
original and filtered lists. All three checked parsing entry points
guarantee all four checks on success. A file that passes the literal
checks can still fail a later check.

The [constant letter reader](specs/ConstantText.antt) recognizes the
Unicode aliases for letters in `None`, `True` and `False`. It returns
the ASCII letter and the original UTF-8 width. An unmapped character
retains its first byte and width. A malformed sequence consumes one
byte. A read at or beyond the end returns zero with width one.
The [examples](specs/ConstantTextExamples.antt) check all 179 non-ASCII
aliases in the Unicode 16 identifier table.

The [constant name check](specs/ConstantMatch.antt) matches the whole
byte range and requires it to be longer than the ASCII spelling.
For example, `Ｎone` is an alias and `None` is an ordinary keyword.
The proof rules out a match if a letter extends past the end or bytes
remain after the last letter. It also justifies skipping the check
when the first byte is ASCII other than `N`, `T` or `F`, or when no
non-ASCII character in the source maps to an ASCII letter.

The [source scan](specs/PlainSource.antt) checks this last condition
in windows of 256 bytes. ASCII windows pass immediately. In other
windows the letter reader can read beyond the window to finish a
character. One example splits `º` across bytes 255 and 256. The first
window detects the alias for `o`.

The [field state](specs/FieldState.antt) records the brace depth at
the start of each open f-string or t-string. The [transition proof](specs/FieldToken.antt)
shows that the current depth and the saved outer depths agree with a
stack, including when a new string reuses a saved slot. Both the buffer
length and the brace depth stay within the number of tokens processed.
An equals sign exactly three braces above the innermost starting depth
sets a pending flag. If the next significant token is `!`, `:` or `}`,
the checker reports its start. A name that is an alias for a constant
also fails at its start. The [examples](specs/FieldTokenExamples.antt)
cover nesting, comments, adjacent depths and skipped names.

[FieldCheck](specs/FieldCheck.antt) proves that `check_fields` returns the
result of scanning the significant tokens in order. An error identifies the
first failing token and its start offset. Comments and nonlogical newlines
preserve the pending flag. A pending equals sign alone at the end of the
stream passes this check.

[FieldStream](specs/FieldStream.antt) proves that a successful `check_stream`
also passes the field check. Before skipping any token the loop tests for
an equals sign inside an interpolated string. When none has occurred and
the source contains no constant aliases, the field scan cannot fail.
If the combined scan fails, `check_tokens` repeats the checks in order.
The result gives literal errors priority over field errors, even when
the offending field appears earlier in the token list.

The [public contracts](src/check.rt) preserve those priorities in `check`.
When the literal checks pass, a field error identifies the first failing
significant token and its byte offset. A successful `parse_checked`,
`parse_checked_owned` or `parse_checked_reusing` also guarantees a clean
field scan. A [separate caller](obligations/src/lib.rt) proves these
properties using the published contracts.

[FutureText](specs/FutureText.antt) extends the constant name reader for
`__future__` imports. The reader keeps the UTF-8 width even when a single
character expands to `iv`, `vi` or `st`. The [examples](specs/FutureTextExamples.antt)
cover all 246 additional single-letter mappings, the four characters that
expand to two letters, truncated input and reads at EOF.

The [name buffer proof](specs/FutureBuffer.antt) connects `future_name`
to a scan that spends at most one step per input byte. It checks the
16-byte limit before each character. A final two-letter expansion can
therefore leave 17 bytes. Any further character makes the result empty.
The scan also returns an empty buffer if a decoded character crosses the
end of the requested range.

[FutureSpelling](specs/FutureSpelling.antt) proves the exact decisions
of `future_spelling`, `future_matches`, `feature_name_ok` and `is_future_module`.
ASCII names use the original source range. Other names use the entire
normalized buffer. Only an explicit level of zero and the name `__future__`
identify the module. Examples check Unicode expansions, case sensitivity,
missing and relative import levels, reversed spans and reads past EOF.

[TreeViews](specs/TreeViews.antt) specifies how the checks read a module
body, a statement, an expression and an alias from an arbitrary tree.
The first statement counts as a docstring only if it points to a string
constant. A list can have a readable first entry even if its tail extends
past the end of storage. The [examples](specs/ArenaExamples.antt) check
these cases along with missing nodes and renamed imports.

[ArenaInversion](specs/ArenaInversion.antt) relates these IDs to the
decoded syntax tree. A list decodes to a given sequence of children
exactly when the full slice is present and each ID denotes the child
at the same position. The correspondence holds for every suffix. Each
child can have its own decoding depth. The reverse proof combines these
depths into a single sufficient budget for the list.

[DecodedViews](specs/DecodedViews.antt) proves that each successfully
decoded node preserves what the future import check reads. Module bodies
and imported names keep their order, and an import keeps its module and
explicit level. An alias gives the original name even when it is renamed.
Following an expression statement to its child identifies a docstring
exactly when the decoded child is a string constant.

[ArenaScan](specs/ArenaScan.antt) relates a scan over stored node IDs to
the corresponding prefix or suffix of the decoded list.
[FutureImports](specs/FutureImports.antt) proves that `check_aliases`
checks original names in list order and reports the start of the first
unknown feature. A rename leaves that decision unchanged. Missing IDs
and other node kinds are ignored. The proof covers truncated lists,
including an invalid name before the missing tail.

The same scan proves the result of `check_future_imports` for every tree.
It skips one initial docstring and checks consecutive absolute imports
from `__future__`. A second docstring, a relative import or a missing
statement ends the prefix. The loop proof also covers resuming at any
index and propagating the first invalid alias with its byte offset.

[FutureFeature](specs/FutureFeature.antt) proves the same decision on the
decoded tree. After an optional docstring, take the longest initial sequence
of absolute future imports. The check rejects exactly when one of those
imports names an unknown feature. The proof covers every starting position
in the module body and in each import list. The [examples](specs/FutureFeatureExamples.antt)
trace two renamed features after a text literal and after a bytes literal.

[FuturePriority](specs/FuturePriority.antt) connects this proof to the
public API. Token errors take priority in `check`. If the tokens pass and
the decoded tree has an unknown future feature in the prefix, `check`
returns the exact error from the import scan. A [separate caller](obligations/src/lib.rt)
also proves that every successful checked parse passes the import scan
on its returned tree. For each decoding of that tree, the caller derives
that the prefix contains no unknown feature.

[PatternNumber](specs/PatternNumber.antt) proves the check for a single
complex value in a pattern. Addition and subtraction require a real number
on the left, optionally negated once, and an imaginary number on the right.
The suffix comes from the node's source range. A failure reports the start
of the binary expression. The [examples](specs/PatternNumberExamples.antt)
include conflicting node and literal ranges, both suffix cases, other
operators and missing nodes.

[PatternKeys](specs/PatternKeys.antt) proves that `check_complex_keys`
returns the first error in list order. For every suffix of a decoded
key list, the scan gives the exact same result as checking the expressions
in order. It succeeds exactly when no key in that suffix has an invalid
sum or difference. On a truncated list the checker examines the available
entries. A dangling node ID leaves the scan free to check the next key.

[NodeMarks](specs/NodeMarks.antt) specifies the exact effect of marking
a node, an optional node or a list of nodes. Each position ends up marked
if and only if it was already marked or its ID appears in the available
entries. Repeated IDs have the same effect as one occurrence. IDs outside
the mark array leave it unchanged.

[MarkChildren](specs/MarkChildren.antt) identifies the child IDs marked
by modules, statements, match cases and exception handlers. A match marks
the cases. Each case marks its pattern and body, skipping its guard.
Both forms of `try` mark the body, handlers, `else` and `finally` suites.

[PatternVisit](specs/PatternVisit.antt) connects a visit at any index to
the child marks and the result of the check at that node. In a mapping
pattern, the child patterns are marked even when a key fails. A missing
node leaves every mark unchanged. For a decoded node the result matches
the first invalid complex value or mapping key, including its byte offset.
A visit checks only the current node. Its children are checked separately.

[PatternScan](specs/PatternScan.antt) specifies one descending pass by
`scan_marked`. Each step reads the current marks. The scan visits newly
marked children at lower indices in the same pass unless an error stops
it first. Higher indices have already been examined and may need a second
pass. An error preserves the marks made by the failing visit. The
[examples](specs/PatternNumberExamples.antt) cover both index orders.

[PatternReach](specs/PatternReach.antt) traces the marks from the root
along in-bounds child indices. Given one mark per arena slot and only
reachable nodes marked at entry, a failing pass identifies a reachable
node with the exact error. A successful pass checks every node marked
at entry and marks its children. Marks can only accumulate, so an
unchanged count implies that every final mark was already present at
entry. A successful pass with a marked root and an unchanged count
therefore checks every reachable node, even with cycles and shared children.

[PatternGrow](specs/PatternGrow.antt) connects this result to `grow_marks`.
The loop starts with a scan and repeats after each successful pass that
changes the count. Its trace ends at the first failing pass or the first
stable one. From a marked root with all marks reachable, success rules
out a local error at any reachable node. Failure identifies a reachable
node that produced exactly the returned error.

The [native grammar](specs/PythonGrammar.antt) covers all 199 reachable
rules and 410 ordered alternatives of the pinned CPython grammar after
excluding invalid rules. [Grammar.parse](specs/Grammar.antt) takes a source,
tokens, tree actions and a fuel budget. For every rule and choice of actions,
the grammar finishes from any position through EOF within
`(tokens.length + 1) * 199` fuel. Increasing the budget preserves every
completed answer. The
[recursive examples](specs/PegRuleExamples.antt) use this grammar to collect
name positions for `dotted_name`, `attr` and `name_or_attr`.

[RuleAgreement](specs/RuleAgreement.antt) relates all eleven parser result
shapes to grammar values. It decodes node references against the returned
tree and proves that a successful decoding stays unique as the arena grows.
It distinguishes a miss, a syntax error, depth exhaustion and storage overflow.

All eleven `from_*` functions in [the parser](src/parser.rt) have native
contracts. [RuleTag](specs/RuleTag.antt) proves that each tagged hit
preserves the internal payload, its variant and its end token. A single
node and a singleton list of nodes remain distinct. The reverse conversion
recovers both lists of arguments in order, optional keys and every
parameter field. [Examples](specs/RuleTagExamples.antt) also check that
the conversions preserve misses and error offsets.

The [separate caller](obligations/src/lib.rt) connects `parse_rule` to
the semantic grammar for fifteen rules. Given tokens satisfying
`ParserInput.Ready`, the caller proves that a proposed reply matches a
successful result [if and only if](specs/RuleCall.antt) it is the grammar's
answer with the end position converted to bytes. A hit ends just past the
last significant token consumed. A miss gives `Ok(None)`.

* [Keyword statements](specs/KeywordAgreement.antt) produce a singleton
  tree for `pass_stmt`, `break_stmt` and `continue_stmt`, with the exact
  node kind and byte range.
* [Target lookahead](specs/LeafRules.antt) consumes `(`, `[` or `.` and
  returns a lookahead marker with an empty arena. The same module proves
  that `func_type_comment` always misses in this grammar.
* [Augmented assignment](specs/AugmentedAssignment.antt) returns the
  corresponding operator for each of the 13 spellings. The
  [examples](specs/AugmentedExamples.antt) include `//=` after a comment
  and show why the public end offset still counts the skipped bytes.
* [Lambda parameters](specs/LambdaParameter.antt) accept a name and build
  an argument without an annotation. The proof covers the exact token
  range, the returned tree and the effect of exhausting the parser budget.
* [Numeric patterns](specs/NumericRule.antt) accept a `Number` token for
  both `real_number` and `imaginary_number`. Its source text determines
  whether the raw tree stores `Int`, `Float` or `Complex`. All three
  project to the same numeric AST category with the token's range.
* [Name and wildcard rules](specs/GuardedRules.antt) cover
  `fstring_conversion`, `pattern_capture_target` and `wildcard_pattern`.
  The first consumes `!` and a name and uses only the name's range.
  The other two distinguish a capture from `_` and check the next token.
* [Capture patterns](specs/CaptureRule.antt) first store the name and
  then append a `MatchAs` node. The proof covers both writes. If the
  name takes the last slot, the parser retains it, sets the pattern
  flag and returns `TooLarge`.
* [Star patterns](specs/StarRule.antt) try a capture before a wildcard.
  The outer `MatchStar` spans both tokens. In `*x`, its name spans just
  `x`. In `*_`, it has no name. The proof covers both writes and the
  pattern flag even when the arena was already full.
* [Double-star patterns](specs/PrefixRules.antt) require `**` and return
  the capture target parsed at the next token. The same proof transfers
  a child rule's agreement through ten grammar rules with a leading token.
  The public count includes only rules verified through the executable
  parser.

[Language](specs/Language.antt) uses the complete set of AST actions.
For each of the 199 rules, the [dispatcher](specs/PythonActions.antt) selects
exactly one family and the [certificate](specs/PythonCertificates.antt)
connects that family to the rule's grammar. The fifteen public rule proofs
above use this same dispatcher.

For those fifteen rules, the [public contract](specs/RuleTrace.antt)
preserves the internal token position and the parser state on return.
The [caller](obligations/src/lib.rt) can compare any successful result
or miss with the grammar after [converting token positions to byte
offsets](specs/RuleCall.antt). Distinct positions can share a byte
offset, as [the EOF example](specs/RuleAgreementExamples.antt) shows.
The contract also connects syntax errors to a committed grammar failure,
depth errors to a timeout at depth 600 and storage errors to a full arena.

[Rule observations](specs/RuleObservation.antt) give an equivalent way
to prove agreement at any token position through EOF. The grammar can
time out at the parser's depth limit even when the parser finishes.
Every completed reply must match the grammar at full fuel. Conversely,
a depth error requires a timeout at the smaller budget. A storage error
still requires a full arena. The [choice and sequence proofs](specs/PegObservation.antt)
need evidence only for the path taken. A miss after a cut skips the
remaining alternatives, as the [examples](specs/ObservationExamples.antt) show.

For [six rules that return a child's result](specs/DelegateRules.antt),
the proof checks every alternative against the generated grammar, in
order. These are `annotated_rhs`, `compare_op_bitwise_or_pair`, `import_stmt`,
`pattern`, `closed_pattern` and `maybe_star_pattern`. A miss passes the
updated parser state to the next call at the same token. A hit or an
error ends the search. The [examples](specs/DelegateExamples.antt) use
the native `star_pattern` contract for the first branch of `maybe_star_pattern`.
The transfer theorem requires agreement for each child actually called.
These six rules still need complete proofs through the public entry point.

[File parsing](specs/LanguageFile.antt) filters trivia, checks the final
token and reads optional statements followed by an endmarker.
[StatementGrammar](specs/StatementGrammar.antt) proves that a successful
grammar parse yields a module. Each statement can contribute several
nodes, in source order. The proof records the index of the endmarker
actually consumed, even when the input contains more than one.

Agreement between the executable parser and the grammar remains open
for 184 rules, including the file entry point.

The comparison with the Lean lexical specification, grammar and tree
semantics, and the complete set of seven post-parse checks still use
the linked proofs in `make -C rattle/python verify`.

From `rattle/python/`, build the examples and run the unit and grammar tests.

```sh
bazel build :tokens :tree :bench
bazel test :unit :rules :project_batches :tree_reuse :token_batches
../bazel-bin/python/tokens ../../tools/diff_tokens.py
../bazel-bin/python/tree ../../tools/diff_ast.py
python3.14 ../../tools/bench.py --binary ../bazel-bin/python/bench
```

For the full comparison, run `make -C rattle/python check` from the repository root
with CPython 3.14.10 and the pinned Rust toolchain installed. This checks generated
files and runs the Rattle tests. It checks the Rust reference against CPython,
then compares both implementations' output and exit codes on the same fixtures,
including rejection offsets. It runs both dumpers twice on each input.
The second token dump passes `--batched` after the path to compare every
token kind and byte range from `tokenize_batched`. The second tree dump
passes `--owned` to exercise the batched tokenizer and owned token vector.
It also checks that the benchmarks accept the same paths and count the
same bytes and tokens. Both project modes process
a batch with repeated files, size changes and a syntax error in both orders.
Use `make -C rattle/python corpus` for
the same Rust comparison over Python's standard library.

For a toolchain elsewhere, add `--override_module=rattle=/absolute/path/to/checkout/rattle`
to each Bazel command or pass it to Make as `BAZEL_FLAGS`. It points to the
directory containing `bootstrap.sh`.

## Batched tokenization

`tokenize_batched` accepts one source file and returns the full token stream.
It reads runs of ordinary names, spaces, brackets and punctuation in a loop.
A newline ends the run. Interpolation and ambiguous spellings use the existing
lexer routines. The native agreement proof covers the complete token list
with byte ranges or the exact error variant and offset. It requires no
extra size assumption. The separate linked `Whole.tokenize_agree` proof
uses the `Whole.Public` contracts and requires twice the input length plus
two to fit in `usize`. The `token_batches` tests cover
transitions into the ordinary lexer, including errors after runs of spaces.

## Reusing parser buffers

Create `let mut buffers = ParseBuffers::new();` once per batch. Call
`parse_checked_reusing(source, tokens, &mut buffers)` on each file. The
parser resets its memo table before reusing the allocation. It clears
both the per-token rows and the extra entries for less frequent rules.
The same buffers are safe to use again after an error. Reuse is optional.
If parsing fails after taking the buffers, the parser drops the partial
tree and table. The next parse starts with fresh storage.
If a later check fails, the parsed tree is dropped and the memo table
can be reused.

To reuse the tree allocation too, clear the returned tree's `nodes`,
`lists`, `identifiers`, `optional_lists` and `cmp_operators` vectors once
the tree is no longer needed. Set `buffers.tree = Some(tree);` before
the next parse. The parser resets the root. If any vector is nonempty
it discards the entire spare tree and starts fresh. Drop `buffers` to
stop retaining capacity from large files.

`parse_checked_owned` uses fresh buffers for the same checks. Both entry
points consume the tokens. Use `parse_checked` to keep the token stream.

The linked proof gives all three functions the same `WholeCheck.Outcome`
and `WholeCorrect.Correct` contracts. The owned setup proof starts from
arbitrary buffers and establishes the same initial parser state as the
borrowed path. The file proof covers both the tree and the flag that
allows the parser to skip the complex-pattern check. The reusable path
checks the tokens before consuming them, but a parse error takes precedence
over the saved token error. The `tree_reuse` test compares decoded trees
and errors across calls that share storage.

For inputs where twice the byte length plus four fits in `usize`,
`Whole.checked_agree` combines these contracts. After either tokenizer
succeeds, the other returns the same tokens and any two of the checked
parsers return the same projected tree or the same error.

## Packed benchmark package

Generate a separate package from the proof-erased runtime to test alternative
storage layouts. Run these commands from the repository root after building
the Rust examples. Generation requires a fresh directory. Pass
`--name packed_trial` and replace `packed` with `packed_trial` in the
Bazel labels and output paths to keep a previous build.

```sh
python3.14 -B tools/perf/packed
(cd rattle && bazel test //packed:unit //packed:rules //packed:project_batches //packed:tree_reuse)
(cd rattle && bazel build //packed:tokens //packed:tree //packed:bench //packed:projects)
python3.14 tools/diff_rattle.py --bin-dir rattle/bazel-bin/packed
python3.14 tools/diff_rattle.py --bin-dir rattle/bazel-bin/packed --corpus
python3.14 tools/perf/check_batches.py rattle/bazel-bin/packed/projects
```

Each eight-byte memo row holds a primary and an expression result as
node IDs and relative token lengths. A pending bitwise OR result can use
the empty expression slot. If both rules return the same result, two tag
bits let them share it. Distinct results, large values and other rules
move the row to full-width storage without losing any of the entries.

Common nodes take 32 bytes including their range. The tree keeps uncommon
shapes, extra metadata and spans beyond 32 bits in a separate full-width
vector. Read a node by value with `tree.get(index)`. The grammar tests decode
all the nodes so the original assertions can still borrow fields.

Packed tokens use 12 bytes. The two lexer entry points reject sources
longer than 4,294,967,295 bytes with `LexError::SourceTooLarge` before
scanning. Use the original package for wider offsets. `Token::new` checks
both offsets of a caller-supplied range and `token.range()` widens them.

The packed projects driver and `tree --owned` use `parse_batch`. It counts
all tokens, including comments and non-logical newlines, while writing
only significant tokens into a reusable buffer. Both tokenizer entry
points still return the complete sequence. The lexer counts discarded
trivia separately and reserves the existing 200 bracket slots inline.

During lexing, the batch parser records whether any token could fail the
token checks. A bytes literal, an uncertain conversion, a potentially
invalid escape or an oversized number requests the full checks in their
original order. So does a possible constant alias or an equals sign
inside an interpolated string. The eight-byte name scanner requests
the checks whenever it takes the Unicode path. Other streams
avoid a second walk over the tokens. A caller supplying its own tokens
always gets the full checks.

The batch loop counts discarded comments and continuation lines in place.
It emits a single digit or a run of decimal digits starting with 1–9
directly only before EOF or an ASCII separator other than a dot. Other
numbers go through the ordinary number scanner. The integer digit limit
applies on both paths.

The first eight bytes of an ASCII-starting name are checked in parallel.
A high bit or a separator stops the ASCII scan. The Unicode scanner takes
over at a high bit. Near EOF the original name scanner handles the tail.
For ASCII-starting names of two to eight bytes, the packed batch lexer
uses the first byte, last byte and length to select a keyword candidate.
It compares the entire name as a zero-padded word. Name bytes cannot
include NUL. With fewer than eight bytes left in the source it calls the
ordinary classifier. Generation checks that every keyword kind is present
and that no two spellings compete for the same slot.

The packed parser selects an attribute, call or subscript from the next
token after a cached primary and caches each intermediate attribute.
If the generator probe finds a plain argument followed by a comma or a
closing parenthesis, the call reuses that expression. Calls with up to
three positional arguments can write the argument list directly from
a local array. Other calls retain the generator and keyword alternatives.
Each keyword group accumulates its two lists in a single loop, leaving
a trailing comma for the caller. A plain subscript can reuse the lower
bound from the slice probe when neither a colon nor a walrus follows.
For binary operations the parser walks the left operand once, then
parses each right operand with the
original precedence rule and depth budget. Near the depth limit it uses
the original layered rules.

The first token selects keyword and compound statement alternatives.
Decorators and `async` keep their original probe order. The parser still
checks the soft keywords `match` and `type`. A bare name before `=` skips
annotation probes at full depth and skips the temporary target vector
only when the existing lookahead rules out another target. The two
assignment scans test their own marker sets through token offset 32.
Common statements write their fields directly to the packed tree.

The packed projects driver reuses a 2 MiB input buffer in both modes.
It clears the buffer before each read and replaces it after larger inputs.
File reads remain outside the parser timer. In the default mode, the first
timed parse reserves space for 262,144 tokens and memo rows, 8,192 extra
rows and a corresponding tree arena. These empty vectors use more virtual
address space up front. On Linux the pages become resident as the parser
writes to them. The vectors can grow. A rejection or a file over 2 MiB
drops the parser buffers and releases cached allocations. The next parse
starts fresh. The separate `--compact` mode keeps its size-band policy.

To profile the packed batch driver, start with the same inlining hints
as the original parser. Build `rattle/python/hot.txt` with the training
command below. The counter compiler needs a matching Rattle source tree.

```sh
make -C rattle/python train COVERAGE=98
grep '^c ' rattle/python/hot.txt > rattle/packed/hot.txt
python3.14 tools/pgo/rattle_blocks.py rattle/packed/hot.txt "$COUNTER_TREE" "$COUNTER_BIN" \
  --projects rattle/packed
(cd rattle && bazel build //packed:projects.calls //packed:tree.calls //packed:tokens.calls //packed:bench.calls)
python3.14 tools/diff_rattle.py --bin-dir rattle/bazel-bin/packed --calls
python3.14 tools/perf/check_batches.py rattle/bazel-bin/packed/projects.calls
```

The counter driver reads the sorted top-level Python files under `tools/`
twice, using the same project parser and buffers for both passes. Use
`--training-dir` to supply a fixed snapshot. Compare file, byte and token
counts between builds. Keep the measured projects out of the training set.
Only the temporary instrumented executable uses the unproved linker.

The generated package has its own Bazel verdict. The original parser’s
functional correctness proofs apply only to the original package. The packed
version relies on differential tests for equivalence.

## Performance

Run `make -C rattle/python bench` to compare Rattle at O3 with Cargo's ordinary
release profile. All three Rattle programs use O3 with fallback disabled.
The benchmark runs the two implementations in alternating order and checks
that they accepted the same files and counted the same bytes and tokens.
Each measurement is the median of six rounds, using the best of seven
repetitions per stage in each round.

To compare against Rust's profile-guided release, run `make release` in
the repository root and use its executable explicitly. Pin the process
to an available logical CPU on an idle native x86-64 Linux host.

```sh
taskset -c "$CPU" python3.14 tools/bench_rattle.py \
    --rust "target/pgo/$(rustc --print host-tuple)/release/examples/bench" \
    --rattle rattle/bazel-bin/python/bench
```

The final line reports median process CPU time per round. It includes
startup, file reads, input selection and every stage in all seven
repetitions. Use the `tokenize + parse_checked` row for end-to-end
elapsed time. Check the fixture and corpus comparisons before timing.

Run `make -C rattle/python whole` to build all three programs with whole-program
optimization at O3 and check them against Rust on the fixtures and the
standard library. Fallback stays disabled. To time that build, use
`--rattle rattle/bazel-bin/python/bench.whole` in the command above. It uses
the same benchmark inputs and does not require a training profile.

With GNU `nm` and `qemu-x86_64` from QEMU user mode installed, run
`make -C rattle/python calls` to train the O3 inliner and repeat both comparisons.
The trainer runs `bench.whole 0` on the same `tools/*.py` files as Rust PGO.
It counts transfers to the entry addresses of Seedbed functions with
plain names. These counts include tail calls. They omit generated symbols
and code already inlined. The trainer writes the most frequent pairs
covering 70% of the observed transfers by default, up to 1,500 pairs, to `hot.txt`.
This profile supplies call hints only. It has no block counts.

Use `--rattle rattle/bazel-bin/python/bench.calls` for the native timing run.
Only training uses QEMU. The pinned compiler checks the final executables
with fallback disabled. Rerun `make -C rattle/python calls` after source changes
to refresh the profile. The default build ignores it.

Use `make -C rattle/python calls COVERAGE=95` to try a larger set of inlining
hints. The percentage must be an integer from 1 to 100. More inlining
can increase executable size. Time each variant on the same native host
before choosing a profile.

### Training with block counts

The optional second pass needs a separate counting compiler. In an
isolated copy of the pinned, bootstrapped Rattle source, follow
[Rattle's profiling instructions](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tools/profile)
to apply `tools/profile/counting.patch` and build that compiler with
`tools/profile/build.sh`. Keep the original compiler and its sources
unchanged for Bazel. Run training on trusted sources in an isolated
Linux environment. The counting compiler and the instrumented training
program run without a verdict.

From the Seedbed root, point `COUNTER_TREE` at the patched directory
containing `compiler/base/src/counts.rt` and `library/`. Set `COUNTER_BIN`
if the counting compiler is outside its default `build/marks/rattle`.

```sh
make -C rattle/python calls COUNTER_TREE=/path/to/counting/rattle
taskset -c "$CPU" python3.14 tools/bench_rattle.py \
    --rust "target/pgo/$(rustc --print host-tuple)/release/examples/bench" \
    --rattle rattle/bazel-bin/python/bench.calls
```

Set `TRAIN_REPETITIONS=1` to include one benchmark repetition after
selecting files and counting tokens. This exercises the tokenizer,
parser and checker separately and then the whole pipeline. The setting
applies to both training passes. The default of zero trains on input
selection and token counting alone.

`tools/pgo/rattle_blocks.py` compiles the benchmark with the inlining
hints and runs it on the training files. Both passes check the accepted
paths, totals and requested timing rows. Only the call hints, function
counts and block marks go into `hot.txt`. The temporary counters stay
in the training program. The ordinary compiler builds all three final
programs with fallback disabled, then the fixture and corpus comparisons
run as for call-only training.

### Five Python projects

From the repository root, build the three Linux drivers and choose an
available logical CPU. The first run downloads pinned snapshots of Django,
pandas, SymPy, PyTorch and Home Assistant. The runner checks the paths and
contents of the Python files on every run. Ruff is a dependency of the
isolated benchmark package only.

```sh
cargo build --locked --release --manifest-path tools/perf/projects/Cargo.toml
(cd rattle && bazel build //python:projects)
bin=tools/perf/projects/target/release
python3.14 tools/perf/projects.py --root target/projects --cpu "$CPU" \
    --binary ruff "$bin/ruff" --binary rust "$bin/rust" \
    --binary rattle rattle/bazel-bin/python/projects --compact --rounds 8 \
    --output target/projects.json
```

For a profiled run, train as above and build `//python:projects.calls`. Use that
executable for `rattle` and add `--binary baseline rattle/bazel-bin/python/projects`
to keep the original O3 result. Use a multiple of the number of variants
for balanced rotation. Record how each binary was trained.

The default order is by path, or largest first with `--compact`.
Use `--order path`, `reverse`, `size` (largest first), `smallest`, `alternating`
(largest then smallest remaining) or `shuffle` to set the same order for all
binaries. With `--order shuffle`, pass `--seed N` to vary the permutation.
The JSON records the order and any shuffle seed (default zero).

To check a sweep, save one report per order and CPU in a dedicated directory.
Use all six orders with at least one shuffle seed, the same binaries and
the same number of complete driver rotations throughout. For example, with
eight rounds and four drivers including the previous packed build, run
`python3.14 tools/perf/check_orders.py target/orders/*.json`. It pools the
samples across CPUs separately for each project and order, keeping different
shuffle seeds separate. It exits unsuccessfully if the `rattle` median ties
or exceeds either Rust or Ruff on parser time or peak RSS. Extra drivers
such as the previous packed build remain in the reports for comparison.

For a stricter comparison, include a previous build as `--binary base PATH`
on every run. This example requires at least 20% less median parser time
than Rust and median peak RSS at most the previous build's for every
project and order. The strict wins against both references still apply.

```sh
python3.14 tools/perf/check_orders.py --min-rust-percent 20 --rss-baseline base --per-cpu target/orders/*.json
```

With multiple CPUs, `--per-cpu` applies all thresholds to each CPU as
well as the pooled measurements. A CPU-specific failure includes its CPU
number. A single CPU contributes only one set of comparisons.

The extra `rattle-compact` row
uses the same binary as `rattle`. It drops the parser buffers and releases
cached allocations immediately after parsing each file of at least 256 KiB,
before reading the next file. For smaller files it reuses buffers in the same
32 KiB size band and releases them when the next input changes bands,
including transitions out of the smallest band. These thresholds do not
bound an individual file's working set.

The project drivers use the same timed loop. Rust keeps its token vector
and calls `parse_checked`. Rattle calls `tokenize_batched`, records the full
token count and passes the vector to `parse_checked_reusing`. It clears the
tree after each successful parse and reuses the storage and memo table
across the batch.
The timer includes clearing the tree, any intermediate releases and
dropping the final parser buffers. The separate `bench` program still
trains and times the borrowed API.

When there is no spare tree, the owned parser groups initial node allocations
so that files with similar token counts can reuse the same heap pages.
For 5,001 to 39,999 significant tokens it rounds the count up to a multiple
of 2,500 nodes. For 40,000 to 262,144 tokens it rounds up to a multiple of
20,000. At 104 bytes per node these steps are about 254 KiB and 2 MiB.
Outside that range it keeps the borrowed parser's estimate of one slot
per significant token plus one eighth. These choices can reserve more
space for an individual file. The arena can still grow as needed.

Every project starts with a validation run for each variant. Only Django's
intentional syntax error is excluded from timed runs. The runner checks
accepted paths and requires Seedbed's total token count to exceed Ruff's by
the number of files. Use the fixture comparisons above to check tree contents.

Each sample starts a fresh process. Parser wall time includes UTF-8
validation, tokenization, checked parsing and disposal. Each driver reads
one file at a time outside the timer. Process CPU time and Linux peak RSS
include startup and file reads. The table shows medians and the JSON
retains all samples and executable hashes.

### Measurements

On an AMD Ryzen 5 3600 running Linux, pinned to one logical CPU, both
accepted all 655 files in the Python 3.14.7 standard library installed
there (11,774,511 bytes and 1,615,991 tokens). These two runs used the
Rust code at `b188f39e` with rustc 1.96.0. Neither build used a training
profile. Times include tokenization, parsing and the check pass.

| Run | Rust release | Rattle O3 |
| --- | ---: | ---: |
| 1 | 107.15 ms | 110.26 ms |
| 2 | 112.61 ms | 110.79 ms |

The order reversed between runs. This workload shows no clear overall
speed advantage for either compiler. Rattle tokenized faster in both runs.

### Matched builds after the port

Both libraries come from the same revision and trained on the same
`tools/*.py` files. The Rattle build uses call hints covering 98% of the
observed transfers and block counts. The machine is the same Ryzen 5 3600,
pinned to one logical CPU per run. The table gives medians for `tokenize`
plus `parse_checked` over six alternating rounds, best of seven in each.
The installed library has 655 files. The full library is `Lib/` from the
CPython 3.14.10 source release, where both accept 1,866 of 1,873 files
(36,995,931 bytes and 6,495,459 tokens).

| Files | CPU | Rust | Rattle | Rattle / Rust |
| --- | ---: | ---: | ---: | ---: |
| Installed | 2 | 70.57 ms | 72.92 ms | 1.033 |
| Installed | 4 | 70.32 ms | 72.71 ms | 1.034 |
| Installed | 5 | 70.41 ms | 73.00 ms | 1.037 |
| Full | 2 | 266.45 ms | 276.55 ms | 1.038 |
| Full | 4 | 266.30 ms | 276.08 ms | 1.037 |
| Full | 5 | 266.98 ms | 276.29 ms | 1.035 |

On the full library Rattle took 1.084 to 1.092 times as long to tokenize,
1.006 to 1.010 times as long to parse and 0.926 to 0.939 times as long to
check. The profiled token and tree dumpers also matched Rust on the fixtures
and on all 1,873 files. The profiled builds follow the same verified source.
The byte comparison with the linked proofs covers the default O3 `bench`.

### Speed by syntax, memory and proof size

This comparison times the full library and 11 synthetic files, each about
1 MiB of one repeated piece of syntax. It covers an ordinary and a profiled
build of each parser. A ratio below 1 means Rattle was faster. Ranges cover
nine measurements, from three runs on logical CPUs 2, 4 and 5. The last
column is the median of the nine ratios for the whole pipeline.

The two pairs differ in more than the profile. Both Rust builds use fat
link-time optimization with one codegen unit. The ordinary Rattle `bench`
uses O3 without whole-program optimization, and `bench.calls` adds both
whole-program optimization and the profile. The gain between the two
tables cannot be credited to the profile alone.

Ordinary builds, Rattle / Rust:

| Files | `tokenize` | `parse` | `check` | Whole | Whole, median |
| --- | ---: | ---: | ---: | ---: | ---: |
| Library | 0.845 to 0.971 | 1.039 to 1.134 | 0.921 to 1.012 | 1.010 to 1.080 | 1.019 |
| `names` | 0.959 to 0.990 | 1.122 to 1.136 | 1.016 to 1.047 | 1.067 to 1.087 | 1.080 |
| `numbers` | 0.969 to 0.989 | 0.661 to 0.671 | 0.860 to 0.883 | 0.744 to 0.750 | 0.748 |
| `strings` | 0.765 to 0.789 | 1.061 to 1.094 | 0.787 to 0.816 | 0.916 to 0.940 | 0.935 |
| `docstrings` | 1.704 to 1.764 | 1.006 to 1.039 | 1.339 to 1.365 | 1.268 to 1.283 | 1.270 |
| `unicode` | 1.009 to 1.023 | 1.185 to 1.220 | 0.760 to 0.815 | 1.050 to 1.069 | 1.056 |
| `fstrings` | 0.867 to 0.885 | 0.663 to 0.758 | 0.891 to 0.918 | 0.741 to 0.790 | 0.785 |
| `comments` | 0.704 to 1.178 | 1.984 to 3.359 | 0.888 to 1.504 | 1.040 to 1.829 | 1.796 |
| `calls` | 0.905 to 0.929 | 0.469 to 0.482 | 1.048 to 1.082 | 0.527 to 0.543 | 0.531 |
| `operators` | 0.909 to 0.929 | 0.780 to 0.795 | 1.030 to 1.048 | 0.798 to 0.827 | 0.824 |
| `parentheses` | 0.988 to 1.073 | 0.862 to 0.890 | 1.054 to 1.085 | 0.879 to 0.897 | 0.894 |
| `blocks` | 0.887 to 0.903 | 0.847 to 0.855 | 1.019 to 1.063 | 0.887 to 0.892 | 0.890 |

Profiled builds, Rattle / Rust:

| Files | `tokenize` | `parse` | `check` | Whole | Whole, median |
| --- | ---: | ---: | ---: | ---: | ---: |
| Library | 1.074 to 1.098 | 1.002 to 1.013 | 0.929 to 0.945 | 1.031 to 1.039 | 1.036 |
| `names` | 1.329 to 1.377 | 1.247 to 1.270 | 1.009 to 1.038 | 1.269 to 1.291 | 1.286 |
| `numbers` | 1.041 to 1.060 | 0.631 to 0.644 | 1.020 to 1.070 | 0.742 to 0.751 | 0.749 |
| `strings` | 1.134 to 1.146 | 1.114 to 1.129 | 0.945 to 0.964 | 1.089 to 1.102 | 1.101 |
| `docstrings` | 2.184 to 2.202 | 0.811 to 0.828 | 1.015 to 1.023 | 1.205 to 1.214 | 1.211 |
| `unicode` | 0.967 to 0.993 | 1.103 to 1.124 | 0.866 to 0.898 | 1.000 to 1.021 | 1.009 |
| `fstrings` | 1.028 to 1.054 | 0.728 to 0.734 | 0.996 to 1.029 | 0.781 to 0.788 | 0.785 |
| `comments` | 1.353 to 1.386 | 2.983 to 3.133 | 1.535 to 1.666 | 1.899 to 2.044 | 1.918 |
| `calls` | 1.072 to 1.096 | 0.380 to 0.384 | 1.033 to 1.105 | 0.449 to 0.460 | 0.453 |
| `operators` | 1.033 to 1.062 | 0.706 to 0.721 | 1.041 to 1.067 | 0.766 to 0.777 | 0.770 |
| `parentheses` | 1.340 to 1.349 | 0.716 to 0.747 | 1.102 to 1.148 | 0.766 to 0.781 | 0.771 |
| `blocks` | 1.069 to 1.130 | 0.826 to 0.834 | 1.059 to 1.076 | 0.897 to 0.903 | 0.901 |

Median speed of the whole pipeline in MB/s:

| Files | Rust ordinary | Rattle ordinary | Rust profiled | Rattle profiled |
| --- | ---: | ---: | ---: | ---: |
| Library | 94.2 | 91.2 | 138.5 | 133.7 |
| `names` | 115.8 | 107.3 | 190.8 | 148.1 |
| `numbers` | 33.5 | 44.9 | 43.8 | 58.5 |
| `strings` | 90.9 | 97.2 | 166.2 | 151.0 |
| `docstrings` | 439.1 | 344.9 | 601.2 | 497.2 |
| `unicode` | 156.0 | 147.1 | 254.3 | 252.4 |
| `fstrings` | 19.1 | 24.4 | 23.9 | 30.5 |
| `comments` | 713.1 | 398.7 | 796.9 | 415.3 |
| `calls` | 27.2 | 50.7 | 33.0 | 73.0 |
| `operators` | 22.0 | 26.7 | 27.5 | 35.8 |
| `parentheses` | 7.8 | 8.8 | 8.8 | 11.4 |
| `blocks` | 37.8 | 42.5 | 46.2 | 51.3 |

With the ordinary builds, Rattle was faster on `numbers`, `strings`,
`fstrings`, `calls`, `operators`, `parentheses` and `blocks`. Rust was faster
on `names`, `docstrings`, `unicode` and `comments`. Rust was also ahead on
the library in all nine measurements, but the size of that lead is unclear.
The median is 1.019 and the range is 0.070 wide.

With the profiled builds, Rattle was faster on `numbers`, `fstrings`,
`calls`, `operators`, `parentheses` and `blocks`. Rust was faster on the
library, `names`, `strings`, `docstrings` and `comments`. The two are too
close to separate on `unicode`, where the ratios start at 1.000. The largest
gaps are `calls`, where Rattle took 0.453 times as long, and `comments`,
where it took 1.918 times as long. No profile was taken to explain the gaps.

#### Spread

Each run started at a load below 1, but the shared host was busier during
the runs. The one-minute load at the end was 2.9, 4.8 and 2.1, which includes
the benchmark itself. The aim was a spread of at most 0.03 between CPUs and
runs. Some rows still exceeded it after a third run. No run was discarded.

For the whole pipeline, four of the 24 rows exceeded 0.03:

- Ordinary `comments`: run 1 on CPU 5 gave 1.040, because Rust took 2.55 ms
  there and 1.45 to 1.48 ms elsewhere. The other eight ratios are 1.774 to
  1.829.
- Ordinary library: run 3 gave 1.010 to 1.080. Both parsers were slower in
  that run. Rust took 392.68 to 522.02 ms, against 367.04 to 367.50 ms in
  run 2, where the ratios are 1.019 to 1.023.
- Ordinary `fstrings`: run 3 gave 0.741 to 0.757. The first two runs gave
  0.779 to 0.790.
- Profiled `comments`: run 2 on CPU 2 gave 2.044. The other eight ratios are
  1.899 to 1.933.

The other 20 rows stayed within 0.03. The profiled library ranged from 1.031
to 1.039. The section above reports 1.035 to 1.038. Single stages vary more.
The check stage exceeded 0.03 on 7 of 12 ordinary rows and 6 of 12 profiled
rows. It is short on a 1 MiB file. The median Rust check took 0.06 to 0.07 ms
on `comments` and at most 3.48 ms on any synthetic file. Small differences
there mean little.

#### Memory and executable size

Peak memory is for one repetition on the full library and includes the input
files. Ranges cover the three runs. Sizes are after `strip`.

| Binary | Peak memory | Stripped size |
| --- | ---: | ---: |
| Rust ordinary | 54,144 to 54,148 KiB | 583,240 bytes |
| Rattle ordinary | 91,836 to 91,840 KiB | 453,192 bytes |
| Rust profiled | 54,016 to 54,144 KiB | 662,632 bytes |
| Rattle profiled | 91,964 to 91,968 KiB | 526,920 bytes |

Rattle used about 1.70 times as much memory in both pairs. Its stripped
executable was 22% smaller in the ordinary pair and 20% smaller in the
profiled pair.

#### Method

The machine is an AMD Ryzen 5 3600, a shared Linux host. Python 3.14.10 ran
the scripts and supplied `Lib/`, where both accept 1,866 of 1,873 files
(36,995,931 bytes and 6,495,459 tokens). `tools/perf/workloads.py` writes the
synthetic files. Each measurement is the median of six alternating rounds,
best of seven in each. Rust used rustc 1.96.0. The sources of both parsers
are those of commit `1ecd73950`, unchanged since `a7665d7ba`.

| Binary | SHA-256 starts with |
| --- | --- |
| Rust ordinary | `673dad11` |
| Rattle ordinary, `bench` | `73812731` |
| Rust profiled | `ea09aa58` |
| Rattle profiled, `bench.calls` | `704d4b25` |

Both profiled builds trained on the same `tools/*.py` files. In that copy
`tools/native_check.py` had two more blank lines at the end than in the
commit.

The ordinary Rust binary comes from
`cargo build --release --locked --package seedbed_python --example bench`
and the profiled one from `make release`. `make -C rattle/python build` gives the
ordinary Rattle binary. The profiled one used call hints covering 98% of the
transfers and block counts, as `make -C rattle/python calls` does when
`COUNTER_TREE` is set. See
[Training with block counts](#training-with-block-counts). Then run this from the repository root on an idle machine, with
`CPYTHON_SOURCE` set to the unpacked CPython 3.14.10 source release.

```sh
R=target/pgo/x86_64-unknown-linux-gnu/release/examples/bench
PYTHONPATH=tools python3.14 tools/perf/builds.py \
    --pair ordinary target/release/examples/bench rattle/bazel-bin/python/bench \
    --pair profiled $R rattle/bazel-bin/python/bench.calls \
    --library "$CPYTHON_SOURCE/Lib" --cpu 2 4 5 --output builds.json
```

These results are a report. `make check` has no threshold for them.

#### Proof size

`python3.14 tools/perf/proof_size.py` counts tracked files and lines.

| Side | Group | Files | Lines |
| --- | --- | ---: | ---: |
| Rust | program | 33 | 22,051 |
| Rust | specification | 26 | 7,807 |
| Rust | proofs | 711 | 121,917 |
| Rust | generated model | 2 | 36,319 |
| Rattle | program and contracts | 34 | 26,104 |
| Rattle | specification | 16 | 1,855 |
| Rattle | proofs | 4 | 2,295 |
| Rattle | proofs linked to the extracted model | 486 | 62,666 |
| Rattle | proof generators | 34 | 16,067 |

This is not a contest, because the groups do not hold the same things:

- The Rust program includes tests and generated files. The Rattle program
  includes contracts and inline tests.
- The Rust specification includes the generated grammar and the examples.
- The linked group includes the Lean files and templates in
  `rattle/python/reference`. It builds on the model translated from Lean, so
  Rattle's exactness proofs reuse the Lean work.
- Rust's generated model is tracked and counted. Rattle's extracted model
  and the proofs its tools generate are not tracked, so they are missing.
- The proof generators include tools that also run or compare the checks.

Lean adds no code to the Rust binary, so the speed tables compare Rust with
Rattle. Proof checking time was not compared. The Lean build ran on ARM64
and the native Rattle build on x86-64.

### Matched builds before the port

These runs trained both implementations on the same `tools/*.py` files.
The machine was the same Ryzen 5 3600, pinned to one logical CPU per run.
Each run accepted all 655 files of the installed standard library
(11,834,967 bytes and 1,625,004 tokens). The table gives medians for
`tokenize` plus `parse_checked`. The matched Rust is the parser at
`288fa986`, which the Rattle library followed at the time.

| CPU | Matched Rust | Rattle | Rattle / Rust |
| --- | ---: | ---: | ---: |
| 2 | 76.86 ms | 80.45 ms | 1.047 |
| 4 | 76.48 ms | 80.59 ms | 1.054 |
| 5 | 76.48 ms | 80.60 ms | 1.054 |

By stage, Rattle took 1.077 to 1.086 times as long to tokenize and 1.048
to 1.052 times as long to parse. Its check pass took 0.856 to 0.860
times as long. A second set of runs used the Rust parser with the eleven
[later optimizations](#rust-and-rattle-at-the-same-revision), which the
Rattle library did not have yet.

| CPU | Current Rust | Rattle | Rattle / Rust |
| --- | ---: | ---: | ---: |
| 2 | 70.54 ms | 80.69 ms | 1.144 |
| 4 | 70.32 ms | 80.87 ms | 1.150 |
| 5 | 70.29 ms | 80.40 ms | 1.144 |

Before these runs the two implementations gave the same tokens on 141
fixtures, the same trees on 2,768 fixtures and the same tokens and trees
on the 655 files. That installation has no `test/` folder, so this
does not repeat the comparison on the full 1,870-file corpus.

### Inlining experiment

At `9e945c89` the trainer read 35 Python files. The held-out sample had
47 standard-library files, 490,345 bytes and 92,821 tokens. Each run of
`bench 0` read the inputs, tokenized and parsed them with checks, then
tokenized them again to count tokens. The counts below estimate executed
x86 instructions from QEMU block traces and decoded block lengths.

| Whole-program O3 | Call hints | Instructions | Executable bytes |
| --- | ---: | ---: | ---: |
| No profile | 0 | 65,362,021 | 476,576 |
| 70% | 34 | 60,898,819 | 492,472 |
| 90% | 90 | 58,110,604 | 524,360 |
| 95% | 138 | 57,642,672 | 552,576 |
| 100% | 404 | 58,430,020 | 660,768 |

The 95% build used the fewest instructions on this sample. Its output
also matched Rust on 141 token fixtures, 2,765 tree inputs and 1,870
standard-library files.

### Matched profile training

Both compilers trained on the same 40 files from `tools/*.py` at
`1de4d908`. To reproduce the training set, use that revision for
`make release` and the block profiling commands above. The two Rattle
builds used 138 call hints at `COVERAGE=95` and 170 at `COVERAGE=97`.
Both passed the native proof checks and matched Rust on the 141 token
fixtures, 2,765 tree inputs and 1,870 standard-library files.

Each row pairs the Rust PGO release with one checked Rattle build on
the same logical CPU of the Ryzen 5 3600. The workload is the 655 files
above. Times are for `tokenize + parse_checked`, taking the median of
six alternating rounds and the best of seven repetitions per round.

| Coverage | CPU | Rust PGO | Rattle | Rattle / Rust |
| ---: | ---: | ---: | ---: | ---: |
| 95% | 2 | 79.21 ms | 83.68 ms | 1.056 |
| 95% | 4 | 86.89 ms | 98.03 ms | 1.128 |
| 95% | 5 | 89.66 ms | 96.23 ms | 1.073 |
| 97% | 2 | 78.83 ms | 82.15 ms | 1.042 |
| 97% | 4 | 92.60 ms | 96.92 ms | 1.047 |
| 97% | 5 | 92.15 ms | 99.52 ms | 1.080 |

At 97% Rattle took 4.2% to 8.0% longer end to end. Tokenization took
7.5% to 8.7% longer. The parser ranged from 3.9% faster to 3.5% slower,
and the check pass was 9.8% to 12.0% faster. Times varied on this shared
host, including for the same Rust binary. Compare within each pair.

### Vectorizing the ASCII check

The 32-byte loop in `src/lexer/ascii.rt` combines Boolean tests with
`&`. The checked x86-64 build compares two groups of 16 bytes at once.
The native loop invariant is unchanged. The replay in `tools/port_replay.py`
proves that the new accumulator is true exactly when the previous one
was true and the next byte is in `1..=127`.

The comparison below uses the same training files and workload. Both
Rattle builds used 97% coverage, with fresh block counts for the new
loop. Each CPU ran all six orders of Rust, the previous Rattle build
and the new build. Each cell gives the median of the six best-of-seven
times in milliseconds. The last three columns include all three stages.

| CPU | Lexer Rust | Lexer before | Lexer after | Total Rust | Total before | Total after |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 32.678 | 35.429 | 33.639 | 89.877 | 100.687 | 94.573 |
| 4 | 32.128 | 35.198 | 32.974 | 87.566 | 93.730 | 88.334 |
| 5 | 32.514 | 35.326 | 33.424 | 95.494 | 93.791 | 98.948 |

Tokenization took 5.1% to 6.3% less time than before. The whole pipeline
improved on two CPUs and regressed on one. It took 0.9% to 5.2% longer
than Rust. Separate two-program runs against Rust varied from 2.1%
faster to 6.6% slower on the shared host.

### Choosing call coverage with block counts

When `COUNTER_TREE` is set, training defaults to 98% call coverage.
`COVERAGE` overrides either default. The 98% profile selected 194 pairs
and grew the checked benchmark from 552,136 bytes at 97% to 560,248 bytes.

On the same 655 files, each pinned CPU ran eight rounds with four builds,
each in every position twice. The fourth build omitted an inlining hint
for `primary_raw`. The table gives median end-to-end times in milliseconds
using the best of seven repetitions in each round.

| CPU | Rust PGO | Rattle 97% | Rattle 98% |
| ---: | ---: | ---: | ---: |
| 2 | 78.166 | 79.786 | 78.872 |
| 4 | 77.815 | 80.292 | 78.944 |
| 5 | 77.355 | 79.766 | 78.896 |

The 98% build also beat 99% and 100% on all three CPUs in a separate,
noisier comparison. Six alternating rounds against Rust alone put it
between 0.3% faster and 3.6% slower end to end. Parsing still took
4.7% to 8.0% longer. The 98% binaries matched Rust on 141 token cases,
2,765 tree cases and 1,870 standard library files.

### Training on the timed stages

On the 40 training files from `1de4d908`, adding one repetition to
both passes at 98% coverage brought end-to-end times within 1% of
the Rust PGO release on three CPUs. That result depended on the
training set. With all 53 files from `88f623b8`, the extra repetition
improved parsing on all three CPUs but slowed tokenization and checking.
The table gives median milliseconds for `tokenize + parse_checked` on
the same 655 standard library files. Each build ran eight rounds in
rotating order with seven repetitions per round. The Rust control
used one extra repetition during profile generation as well.

| CPU | Rust PGO | Rust control | Rattle default | Rattle with one repetition |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 77.365 | 74.462 | 78.346 | 79.077 |
| 4 | 76.845 | 74.076 | 79.552 | 79.229 |
| 5 | 77.217 | 74.150 | 78.266 | 79.038 |

Both Rattle profiles matched Rust on 141 token cases, 2,765 tree
cases and all 655 files used for timing. The extra repetition build
also matched all outputs and exit codes on the 1,870-file corpus.

## Verification

Run `make -C rattle/python verify` from the repository root for the full proof
comparison on x86-64 Linux. Install the build tools above, the Lean and
Rust toolchains pinned in this checkout, and the extraction target first.

```sh
make tools
rustup target add x86_64-unknown-linux-gnu --toolchain nightly-2026-11-25
(cd .tools/rattle/antt && cargo build --locked --release -p antt -p antt-core)
make -C rattle/python verify
```

The target checks both full exports in AnTT, proves the shared helper
equivalence, compares the required statements, checks the 23 Rust
reference contracts and the direct implementation contracts, and
compares the optimized builds and quoted MIR. It leaves
the results in `.tools/rattle-verification`. For another run, set `PROOFS`
to a fresh directory. Set `RATTLE` to the compiler checkout containing
`antt/` and `rattle/`. Paths are relative to `rattle/python/`.
The default is `JOBS=1`. The sections below describe individual steps
and how to split the work across machines.

### Results at `9e945c89`

The Python experiment started from `b188f39e`. The split run used Lean
and the translator on macOS and the two AnTT kernels on x86-64 Linux
under emulation. Both kernels accepted every declaration in both trees.

| Export | Declarations | Items checked by each kernel |
| --- | ---: | ---: |
| Rust reference | 88,362 | 169,273 |
| Rattle implementation with statement checks | 94,890 | 188,579 |

The second row includes 6,384 additional declarations in
`tree/src/Parity.antt`, one for each of the 5,912 named theorems and
472 examples. The whole-file proof is in
`tree/src/Proofs/CheckedFileTokenize.antt`. It covers the extracted model
under the assumptions in [Checking the Rattle source in AnTT](#checking-the-rattle-source-in-antt).
The direct Rattle contracts cover a smaller part of the library.

After vectorizing the ASCII check, both kernels accepted the same
Rust export and all 94,895 declarations in the updated Rattle export.
Each kernel checked 188,584 items on the Rattle side. The 6,384 statement
checks still passed. For each of the three drivers, erasing the proof
annotations preserved the quoted MIR and the O3 executable byte for byte.

### Rust and Rattle at the same revision

The Rattle library follows the current Rust sources. The eleven optimizations
that came after `288fa986` are included, such as zero-initialized memo rows,
shared simple statements, bounded digit scans, 16-byte string scans and
four-space indentation steps. The two AnTT kernels on Linux ARM64 accepted
all 89,074 declarations of the Rust reference and all 95,628 declarations of
the extracted Rattle implementation with its statement checks. The proofs of
6,404 theorems and examples type-check against the Rust statements under the
helper and array-bound mappings. The comparison of 264 required statements
and imports also passed.

On x86-64 Linux the full native build accepted every contract below. The
quoted MIR of all 147 files and the O3 benchmark executable are
byte-identical with and without the proof annotations. The 23 contracts
against the [Rust
reference](#checking-the-rattle-implementation-against-rust) also passed on
this source, and so did both shared proof modules `TextEq` and `Transport`.
Erasing the specifications for extraction left the MIR and O3 code of all
three programs unchanged. The token and tree dumpers gave the same output
and exit codes as Rust on all 1,873 Python files under `Lib/` in the CPython
3.14.10 source release. Seven of those files are refused by both. See
[Matched builds after the port](#matched-builds-after-the-port) for timings.

### Python 3.14.10 proof comparison

The Rust sources at `288fa986` and the Rattle library at `7eb46961`
include the updated t-string interpolation range. The two AnTT
kernels on Linux ARM64 accepted every declaration in both exports.

| Export | Declarations | Items checked by each kernel |
| --- | ---: | ---: |
| Rust reference | 88,332 | 169,266 |
| Extracted Rattle implementation with statement checks | 94,862 | 188,568 |

The comparison found proof terms for all 6,381 theorems and
examples on each side. Each Rattle proof also type-checked against
the corresponding Rust statement under the helper and array-bound
mappings. The separate comparison of 264 required statements and
imports passed, including `parse_tstring_replacement_field_text`.
On x86-64 Linux, erasing the proof annotations preserved all 147
quoted MIR files for each of the benchmark and token drivers and
all 180 for the tree driver. Each O3 executable was byte-identical.
The direct native contracts below have their own coverage limits.

### Native contracts

The library exports `tokenize`, `tokenize_batched`, `parse`, `parse_rule`,
`check`, `parse_checked`, `parse_checked_owned` and `parse_checked_reusing`.
All 199 grammar rules share a memo table and
a depth budget. The tree dumper uses `parse_checked` by default. The
[whole-file proof](linked/WholeCorrect.antt) covers the borrowed, owned
and reusable checked parsers. The node arena, token
offsets and error values have the same public interface as in the Rust reference.

The library uses Rattle's Rust dialect for indexed loops and plain Rattle for
the ASCII helpers. The contracts in `src/lexer/ascii.rt` specify the character
classes, zero past the end of a slice, and the exact predicate for a 32-byte
block. In `specs/Lib.antt`, `ascii_block_iff` proves that this predicate holds
exactly when at least 32 bytes remain at the given position and each
of the next 32 bytes lies in `1..=127`. The tests vary every byte in every
position and check short tails.

The cursor contracts cover the line rules from `lean/Proofs/Cursor.lean`
and `lean/Proofs/Lexical/LineBlanks.lean`. In `specs/Lines.antt`, a newline
is CRLF, a single CR or a single LF. A backslash joins lines only if a byte
follows the newline. For any starting offset, `scan_blanks` returns the same
stop or error as `between_tokens` for every recursion budget at least as
large as the remaining input. On success each skipped byte is horizontal
whitespace or part of a complete join in the skipped span. `scan_comment`
stops at the first CR or LF, or exhausts the input. The loop invariants and
decreasing measures are in `proofs/Invariants.antt`.

The non-ASCII decoder keeps Seedbed's byte arithmetic. Its contract uses
Unicode scalar values and the bytes of their canonical UTF-8 encoding.
`decode_iff` in `specs/Utf8.antt` proves that a returned pair is exactly
the first non-ASCII scalar at that offset and its encoded width, in both
directions. Missing bytes cannot complete a sequence. ASCII input is
handled separately by callers and gives `None` in this decoder.

`check_text` accepts exactly NUL-free UTF-8. On failure it returns the first
bad offset, with a valid prefix up to that byte. `NullByte` identifies an
actual zero and `UnexpectedByte` identifies a suffix with no valid first
character. The proof in `proofs/SourceText.antt` covers both the 32-byte
ASCII path and the 1,024-byte windows, including multibyte characters that
cross a window boundary. Encoding declarations are a separate check.

Rattle proves that the public `tokenize` terminates without panicking on
every byte slice, subject to Rattle's stack and allocation limits. Every
successful tokenization implies that the entire source is valid NUL-free
UTF-8. On any source that fails this condition, `tokenize` returns the
first text error.

The encoding declaration checker terminates without panicking for every
start within the source. `specs/Declaration.antt` defines the four runs
of bytes it scans, the lowercase `coding:` and `coding=` markers, and
the case-insensitive UTF-8 spellings. Each scan consumes a maximal run.
Codec aliases such as `utf8`, `u8`, `cp65001` and `utf8_ucs2` require
the absence of a byte order mark. The alias scan handles repeated
hyphens and underscores without copying the name.
An error is `UnsupportedEncoding` at the start of a nonempty encoding
name that fails the spelling test. `Checked` requires the first nonempty
match after the leading `#`, even when that name is unsupported. The
second line is eligible only when the first ends with LF, contains no
declaration and passes the blank-or-comment check. A carriage return
as its first nonblank byte passes that check.

`encoding_unique` proves that two results for the same source agree.
On valid text with an unsupported declaration, `tokenize` terminates
without panicking and returns the specified error. On successful setup
the lexer starts at offset zero or just after the three-byte UTF-8 byte
order mark, with exactly that token if present. Its stacks are empty.
`push` appends one token without changing the other fields. `emit` also
advances the cursor to the supplied end and marks the line as having a
token.

The main loop preserves the bound on live indentation levels. Each
successful `lex_step` advances the byte position. In code, indentation
and blank scanning can leave the position unchanged. In that case the
next token must consume input. Inside a string, either a delimiter or a
nonempty piece of text advances the cursor. The number of bytes remaining
therefore decreases on each iteration. This proves progress independently
of whether the final token sequence agrees with the Rust model.

The indentation scan advances on both blanks and line continuations.
`advance` proves both column updates for tabs, form feeds and spaces.
If the level count fits the saved indentation stack, `lex_line_start`
preserves that bound and cannot panic. It preserves all earlier tokens.
A successful indent appends one `Indent` covering the supplied range.
During dedenting, every appended token is a zero-width `Dedent` at the
requested offset, including tokens appended before a mismatch. The
decreasing measure also handles a nonzero column at level zero.

Keyword lookup is total. `specs/Keywords.antt` defines a first-match
search over the 35 hard keywords. `tools/test_keyword_tables.py` compares
the spellings, token kinds and order with `Spec.Lexical.keywords`.
Rattle proves that grouping by the first byte preserves this search,
that the comparison consumes the exact byte range, and that lengths
outside 2 through 8 cannot match. An invalid range returns `Name`.

`linked/KeywordLookup.antt` relates this classification to the
extracted `keyword` for every nonempty range within the source.
It proves that the two list searches agree on arbitrary input bytes,
including strings that share a keyword prefix. AnTT checks the
projection of all 35 entries in order and the equivalence of the
byte comparisons. The link uses `keyword_spec_eq` with its original
range hypotheses. Empty and invalid ranges retain the native
`outside` guarantee.

`linked/KeywordSlots.antt` proves an alternative lookup. The index is
`(first + last + 19 * length) % 128`. Only the 35 keywords need
distinct slots. An arbitrary identifier can land in a populated slot,
so the lookup compares the complete byte sequence to the candidate.
`tools/native_keywords.py` generates the table from `specs/Keywords.antt`.
AnTT checks each row against every keyword with the same index and
checks the length of the unpadded spelling. An empty row requires
that no keyword maps to its index. The proof covers all nonempty
source ranges. The default executable still dispatches by first byte.

To build the table variant, start in the repository root with a new
package directory. Use the same Bazel override for Rattle as above.

```sh
python3.14 tools/native_keywords.py rattle/python/wordTable
cd rattle/python
bazel test //python/wordTable:unit //python/wordTable:rules
bazel build //python/wordTable:bench //python/wordTable:tokens //python/wordTable:tree
```

The package replaces the keyword dispatch and its private helpers.
Rattle checks the generated constant against the 128-row proof and
keeps track of the matching prefix through each loop iteration.
The checked length, first byte and last byte select the row.
A different length or a single unequal byte returns `Name`.

To check the link to the original extraction, run
`tools/native_model.py` from the repository root with the usual
implementation and implementation-result directories and the
`--keyword-table` flag. This checks the original program before
substitution, then proves the generated classifier's contract
against the same extracted lookup. It compares the quoted MIR and
O3 executable of the two table builds with and without the extra
contracts. The verdict's axioms go in `keyword-table.verdict.axioms`.
The shared-source extraction remains the first-byte implementation.

Use `--select-sign` with both `tools/native_keywords.py` and
`tools/native_model.py` to include the keyword table and select
a unary operator by its first token. The latter command writes
`sign-choice.verdict.axioms`.

The name scanner terminates and stays within the source when started
on a byte. A successful `lex_name` consumes at least one byte. Its only
error is `UnexpectedByte` at the starting offset. The contract checks
the continuation table for all 256 byte values. For any table with
nondecreasing lower and upper endpoints, `in_ranges` returns true exactly
when some inclusive range contains the code point. The loop invariant
in `specs/Names.antt` keeps every possible match inside the search window.
The search proof assumes the ordering of the selected XID table.

On any starting byte, `lex_number` terminates without a panic. It
advances within the source or reports `UnexpectedByte` between the
start and EOF. In `specs/Numbers.antt`, a radix scan consumes the longest
run of digits in its base. The group scan also accepts underscores
followed by a digit and reports the first offending underscore. The
leading-zero check accepts only zeros and underscores. The number
boundary proof distinguishes the whole words `and`, `else`, `for`, `not`
and `or` from the prefixes `if`, `in` and `is`.

The string prefix scan stops at the first unrecognized or repeated
letter, ignoring case. `specs/Strings.antt` defines the flag mask and the
accepted ordinary, byte, formatted and template prefixes. At a valid
opening quote, the ordinary string scanner terminates without a panic
and success ends just after the matching one or three closing quotes.
`character_end` consumes CRLF together. For a non-ASCII byte it rejects
byte literals and uses the canonical UTF-8 decoder in text literals.
A final backslash reports the opening quote.

For f-strings and t-strings, the contracts distinguish literal text,
fields and both kinds of format specifications. They check the start,
middle and end token kinds, quote tests, doubled braces, context stack
updates and the errors at 149 active strings or three active fields.
Each successful text step advances the lexer. Within the text scan,
each successful character step ends within the input, including escapes
and UTF-8. These bounds do not specify the full token sequence.

`operator` agrees with a longest-first search of the 38 spellings in
`specs/Operators.antt`. A test checks the table against `Spec.Lexical.OP`
after excluding brackets, colons and exclamation marks, which have
separate handlers. The bracket contracts specify the exact token and
state after a push or pop. A mismatch or an opening bracket at the
depth limit leaves the state unchanged. A successful operation needs
room for the next byte offset.

The decimal limit check in `src/check.rt` covers the token scan in
`lean/Proofs/CheckInt.lean`. The contract in `specs/IntDigits.antt` counts
ASCII digits. It exempts numbers starting with `0`, including all-zero
integers and leading-zero floats. Other tokens made of digits and
underscores exceed the limit when they have a nonzero digit and more than
4,300 digits. On rejection the proof identifies the first such token and
requires `InvalidSyntax` at its start. Both paths through `check_tokens`,
including `check_stream`, establish that a successful `check` or
`parse_checked` has no such token.

The combined token scan and the four individual scans for mixed bytes,
conversions, escapes and decimal digits all terminate without panicking,
even on arbitrary token ranges. The string nesting depth is bounded by
the number of tokens already visited. A successful escape step advances
the byte position without crossing the end of the token. These safety
properties do not specify which escapes must be accepted.

The future-import and complex-key scans are also total. The contracts
give the exact kind, source range, starting offset and list element
lookups, including their results outside the tree. `specs/Future.antt`
fixes the ten feature spellings and the level-zero module name
`__future__`. The direct contracts cover both ASCII and normalized names
and bound the normalization buffer. The imaginary-number
test checks the bounds and the final `j` or `J`. These proofs cover the
predicates used by the scans and the order of statements visited by
`check_future_imports`. The order of pattern visits remains open here.

`check` terminates without panicking for any source, tokens and tree,
including cyclic trees. `specs/Marks.antt` defines the count of marked
nodes. The marks start clear, and each visit preserves their length and
every previous mark, even on an error. On a successful pass the count
cannot decrease. The loop continues only if the count changed, so each
further pass uses up at least one previously unmarked node. The
decreasing measure allows one last pass with no change.

The native parser checks its input before entering the grammar. The proof
in `specs/ParserInput.antt` and `proofs/Lib.antt` covers the filter in
`significant_tokens`. It removes comments, non-logical newlines and the
byte order mark. Every other token keeps its kind, byte range and order.
The filter and `start_parser` terminate on every input. Successful setup
gives an empty tree and a valid initial memo table with one row per
retained token.

Call `parse_checked_owned(source, tokens)` when the caller can give up
the vector returned by `tokenize`. Use `parse_checked(source, &tokens)`
when the caller still needs the original tokens. Both paths use the
same grammar. The owned path runs the token checks before overwriting
any tokens and saves their result until parsing succeeds. A syntax error
therefore still takes precedence over a later check.

`compact_tokens` moves significant tokens to the front of the same
vector. The `Compacted` invariant proves that the prefix matches the
ordinary filter and that all unread tokens are unchanged. The write
index never passes the read index. At the end, `resize` can only shorten
the vector or leave its length unchanged, so the fill token never enters
the parser. The vector keeps its original capacity.

On success, `tokenize` returns a list ending with an EOF token whose
start and end are the source length. `completed_end` proves that this
exact token remains last after filtering. The `completed` contract on
`start_parser` uses that result. For a list from the tokenizer, setup
either returns a valid memo table and tokens with that EOF or reports
`TooLarge` above the limit. The contract does not require the caller to
supply a nonempty source.

The contracts for `parse`, `parse_rule` and `parse_checked` guarantee
termination with `TooLarge` above 1,431,655,765 retained tokens. Within
that limit, an empty list or a last retained token other than EOF
guarantees termination with `InvalidSyntax` at offset zero. Setup checks
only the last retained token for EOF.

Rattle proves termination and panic freedom for `parse`, `parse_rule`
and `parse_checked` on arbitrary sources and token lists. There is no
precondition that the tokenizer produced the tokens. Successful setup
establishes memo validity, and every grammar call preserves it.

The grammar tests in `tests/dispatch.rt` also require totality from a
caller of the public library. They compose `tokenize` with `parse_rule`,
with `parse_checked` and with separate calls to `parse` and `check`.
These safety results assume enough stack and heap. They do not prove
that every grammar rule constructs the specified tree.

The string parser checks byte and token indices separately. Prefixes
need no assumption about the supplied token range. Escape and brace
steps advance within the specified end, and the next run of adjacent
literals is nonempty and stays within the list. The contracts for
`parse_string` and `parse_fstring_conversion` prove that a match consumes
exactly one and two tokens, respectively. Neither rule can panic.

With positive depth, a capture target misses exactly when the next
token is not a name, spells `_`, or precedes `.`, `(` or `=`. A wildcard
needs `_` without a following `=`. Both consume one token on success.
Star patterns and double-star captures consume two, so looking back
one token to recover a name stays in bounds. Signed numbers consume
one or two tokens and complex numbers consume three or four. These
bounds concern grammar matches before the later literal checks.

Rattle checks a decreasing measure for
each of the 63 parser loops and for calls within two mutually recursive
groups. The 298 functions in one group use `11 * budget + rank` and the
51 in the other use `4 * budget + rank`. A call at the same budget must
decrease the rank. Spending a budget unit allows any rank in the group.
Run `python3.14 tools/gen_parser_sizes.py` to print the measures for
`proofs/Invariants.antt`. `make generated` checks that they are current.

On success, `parse` and `parse_checked` return a tree whose root is its
last node and whose root kind is `Mod::Module`. Its body occupies the
final slice of the node ID list. The type-ignore slice is empty and
starts immediately after the body. The proof follows the
node returned by `Tree::push` through `add_node`, `finish` and `parse_file`.
The file rule also proves that the token immediately before its returned
position is EOF in the input after filtering. A caller can supply a list
with more than one EOF.

All 520 functions taking a mutable parser preserve its tokens, memo row
count and every existing entry in the five tree arrays on every return,
including errors. They also preserve the validity of a valid memo table.
In `specs/Lib.antt`, `grows` uses `retained_prefix` to prove the native
counterpart of Lean's `Grow`. The row count stays fixed and the five old
arrays are prefixes of the new ones. `memo_after_start` gives one row
per retained token after successful setup and any such call. It rules
out both panic conditions for a subsequent `memo_put` at any position.
For each of the 434 functions that can reach a memo write through a
grammar rule, `tools/gen_parser_frames.py` adds a panic condition.
Given the function's preconditions and a valid initial memo table,
the function cannot panic. Rattle checks every call, including calls
inside loops and mutually recursive rules. The generator leaves
functions with stronger explicit contracts alone.

Successful calls to `add_node` and `finish` add exactly one node.
The preservation proof uses 37 loop invariants in
`proofs/Invariants.antt`. After adding a parser
function, run `python3.14 tools/gen_parser_frames.py` from the repository
root to add any missing clauses. The generator compares executable tokens
before and after each change. `make generated` checks the clauses and the
Rattle build proves them.

All four list append operations on `Tree` are total. Their generated
contracts cover node IDs, optional node IDs, identifier ranges and
comparison operators. Each successful call preserves the old prefix,
appends the supplied items in order and returns their start and count.
If the resulting length exceeds the largest 32-bit unsigned integer,
the call returns `TooLarge`. The proof accounts for writes before the
error, including the item at index 4,294,967,295. Other fields of the
tree remain unchanged in both cases.

The other contracts cover the initial token capacity, widening a 32-bit
node index, and the parser's recursion budget and memo table. Each call to
`descend` consumes one unit or returns `TooDeep` at the current token's
start, with offset zero past the end. The memo contracts bound the slot
index and separate a match's end from the two reserved values. Rattle also
checks that reading the memo table terminates without a bounds failure.

The contracts in `src/parser.rt` and `specs/Memo.antt` give `memo_index`
its exact slot number for each of the fourteen memoized rules. A fresh
table has the requested number of rows with two empty slots in each row,
no extra-row references and no extra rows. The proof of replication uses
`exact_copies` and the derived clone equality for `MemoRow`.

`memo_get` reads the first two slots directly. For the other twelve, a zero
or out-of-range extra-row reference gives `Unknown`. An out-of-range token
position also gives `Unknown`. A slot end of zero means `Unknown`,
4,294,967,295 means `NoMatch`, and other ends return the stored node and
the end minus one. `initial_reads_unknown` proves that every lookup in a fresh table
gives `Unknown`, including positions outside the row array.

The contracts for `encode_memo`, `extra_index` and `memo_put` specify the
stored slot and the exact table after each write. Positions outside the
table leave it unchanged. The two inline slots live in each token row.
The other twelve share a separate row allocated on the first write.
An exhausted row number leaves the table unchanged.

`Memo.Valid` ties the number of extra rows to the number of nonzero
references. It also checks the row count, reference bounds, uniqueness
and both slot widths. `initial_valid` establishes this invariant for a
fresh table of at most 4,294,967,295 rows. `room` proves that a row with
no extra reference can acquire one. `updated` proves that an in-range
write preserves the invariant. `no_panic` excludes both panic conditions
for every valid table. The `start_parser` contract establishes validity
on every successful return. Both `memo_put` and `remember` require an
invalid table for a panic to be possible. Rattle's stack and heap
limits still apply.

`remember` returns the supplied match or miss and records it using
the same write contract as `memo_put`. For a valid table, an in-range
position and a representable match end, `read_remembered` proves that
`memo_get` followed by `memo_found` recovers the original result. This
includes a cached miss.

`write_preserves` proves that writes leave the tokens, arena and row
count unchanged and preserve the layout invariant. For a position in the
table, `read_after_write` recovers every storable entry. A matched end of
at least 4,294,967,294 collides with the two sentinels or exceeds the word
size. `read_unstorable` proves that this case reads back as `Unknown`.
`read_other` proves that every other position and rule still reads its old
value, including lookups outside the table.

`Tree::push` is total under Rattle's allocation model. When the old
node count fits in 32 bits it returns that count as the node ID and
appends exactly the supplied node, preserving every other field. A count
of at least 2³² gives `TooLarge` and leaves the entire tree unchanged.

The Rattle rules for `pass`, `break` and `continue` are total. Their contract
in `specs/Statements.antt` covers every position and depth budget. An empty
budget gives `TooDeep` at the token start or zero past the end. Otherwise a
missing or different token gives no match. A match appends the corresponding
statement with exactly the token's range and advances by one token, or gives
`TooLarge` when the node ID cannot fit. Only a successful match changes the
parser, and only by appending the node. In particular the memo table stays
unchanged. These contracts are checked directly against the three Rattle
functions.

Run `python3.14 tools/gen_rattle.py --check` from the repository root to
check the generated files without writing them. Omit `--check` to refresh
them. The generators read Python 3.14's identifier classes, `Python.asdl`
and `python.gram`. Rule dispatch uses the signatures in `rattle/python/src/parser/`.
The repository's `make generate` also refreshes the generated grammar.
To reproduce the grammar alone, run `python3.14 tools/gen_python_peg.py`
from the repository root. It writes the AnTT module to standard output.
Its inputs are the pinned CPython `python.gram` and `Tokens` files, the
Rattle token and dispatch definitions, and the Python grammar reader.
The standalone proof build uses the committed module directly.

The ordinary Rattle build checks the contracts written here. The separate
implementation run below checks whole-file correctness on the shared source.
The repository root's `make check` runs the Rust reference checks and the
Python tests for the proof tools and benchmark. Run the Linux build,
comparisons and both AnTT kernels separately.

## Extracting the Rattle library

From the repository root, run `make tools`, then
`rustup target add x86_64-unknown-linux-gnu --toolchain nightly-2026-11-25` and
`python3.14 tools/port_runtime.py .tools/rattle-model` with a fresh directory.
The driver copies the executable source from `rattle/python/src`, removing dialect and
target directives, ghost imports, totality annotations and function contracts.
It checks each file against the source embedded in Charon's Linux extraction
before generating the Lean model with Aeneas. It records the original file
hashes in `sources.json`. This trusts the two front ends to give the shared
source the same meaning. The comparison checks source identity only.

## Checking the Rattle source in AnTT

After installing the target above, use a fresh directory for each step.
The first command includes extraction. Run the second on x86-64 Linux with
the same checkout and a copy of the complete dump folder. The toolchain
requirements for the reference run below apply here too.

```sh
JOBS=2 python3.14 tools/port_proofs.py dump .tools/implementation --implementation
JOBS=1 python3.14 tools/port_proofs.py check .tools/implementation .tools/implementation-result
```

The driver checks the grammar isomorphism against the original types, then
removes the original Seedbed library from Lean's search path. It rebuilds
the specialized specifications and proofs against the extracted library.
`reference/Runtime.lean` exports helpers under the names used in the proofs.
`reference/KeywordStep.lean` relates the three keyword implementations to
the parser actions. `tools/port_replay.py` adapts the proof steps for the
changed loops, branches and shared helpers. The check rejects stale inputs,
changed model files, missing required theorems and partial translations.

`seedbed_python.checkpass.tokenize_then_parse_checked_correct` assumes
`U32.max < Usize.max` and `2 * source.length + 4 ≤ Usize.max`. It covers
lexical results and, on tokenization success, parsing and all seven checks.
Successful trees satisfy `CheckedAgrees`, including consumption through EOF.
The Rust specification leaves `TooLarge` unrestricted and does not specify
the precise `InvalidSyntax` offset. The proof concerns the Aeneas model
of the library. It assumes adequate resources and the shared-source
interpretation described above. It does not certify the CLI or establish
a correspondence between Charon and Rattle's internal representations.

### Projecting extracted values into native contracts

After the implementation check, generate the AnTT definitions with

```sh
python3.14 tools/native_types.py \
    .tools/implementation/implementation/SeedbedPython/Types.lean \
    .tools/implementation-result/out/draft/SeedbedPython.Types.jsonl \
    > .tools/Projection.antt
```

The Lean file distinguishes `tree.NodeId` from other 32-bit integers.
The AnTT translation supplies the actual record fields and constructor
names. The generator pairs them for all 125 data types, including the
two single-variant enums translated as records. The implementation dump
explicitly includes `parser.ParseBuffers` because only the Rattle entry
points that reuse storage need it. The generator maps vectors in order,
preserves absent values and reconstructs the native node ID wrapper.
These definitions let a contract compare whole values. They do not prove
that a particular function returns the projected value.

Run the direct proof with the implementation dump and its checked result.

```sh
python3.14 tools/native_model.py .tools/implementation .tools/implementation-result
```

In `linked/Results.antt`, `Agrees` quantifies over each extracted input
that projects to the native argument. It requires the extracted computation
to return a value whose projection equals the actual native output.
The outer return is separate from the parser's own success or error.

The links for `widen` and `memo_found` preserve the entire
32-bit index and both fields of a cached match. Unknown and failed entries
both yield a successful lookup with no match.

`linked/MemoSlots.antt` connects `memo_index` to the ordinal of
each of the fourteen extracted rules. It also checks `decode_memo`
against `decodeSlot` for every slot. End values zero and 4,294,967,295
represent an unused slot and a cached miss respectively.
Other values retain the node ID and decode to the stored end minus one.

`linked/MemoEncode.antt` compares both stored fields with the extracted
`encode_memo`. An unknown entry and a cached miss store node zero with
different end values. A match stores the node and the end plus one when
the end is below 4,294,967,294. Larger ends produce the empty slot.

`linked/MemoRead.antt` connects `memo_get` to `memo_get_exact` for
every table, position and rule. The first two slots come from the row
itself. The other twelve use the row's one-based index into the extra
vector. Zero and out-of-range indices both give the logical empty row.
The result is `Unknown` past the last token row. The proof does not
require a valid table. The linked copy exposes the existing `ReadsRow`
and `ReadsSlot` definitions so the proof can use them directly.

`linked/MemoExtra.antt` compares the index and complete table returned
by `extra_index` at an in-bounds position. A nonzero field gives its
predecessor without a write. A zero field allocates a row of twelve
empty slots and stores its one-based index. If that index exceeds 32 bits
the table stays unchanged.
`linked/Stack.antt` relates the mutable vector access to both the old
element and the result of writing any replacement.

`linked/MemoWrite.antt` compares the complete parser state on every
normal return from `memo_put`. A position past the last row leaves it
unchanged. For an indirect write, the native vector invariant gives
room for the index calculation and the successful bounds check proves
that the extra row exists. Neither comparison assumes a valid table.
The existing panic contract rules out an index panic on a valid table.

`linked/Remember.antt` uses that write proof for both a hit and a miss.
The parser returns the original match even if its end is too large
to store in a slot.

`linked/Cached.antt` compares `memoized` and `left_recursive` for
all fourteen rules whenever the extracted lookup returns a saved
match or miss. It uses the native `memo_get` result to choose the
same branch, then checks the exact answer and unchanged parser state.
An `Unknown` entry runs a new parse or starts the growth loop.
The growth proof below covers that case for `DottedName` and `Attr`.
`Cached.resolve` combines the saved-result proof with an agreement
proof for a fresh call. It splits on the entry the native lookup
actually read. For a saved entry, uniqueness of the extracted lookup
result rules out an extracted `Unknown`.

`linked/CachedArgument.antt` compares `cached_argument` for every
parser state, position and budget. A budget of 32 or less, a closing
parenthesis or a star prevents the lookup. A saved expression match
must end at a closing parenthesis, and the token after the start
must not be `:=`. The bound for advancing to that token comes from
the memo row, even if the token vector is shorter.

`linked/ColdMemo.antt` covers an `Unknown` entry. The proof follows the
dispatch into the rule. An error returns the child's state immediately.
A match or miss passes through `remember`. Both paths compare the entire
final state with the extracted result. `Cached.resolve` gives this
comparison for any initial memo entry.

The generated `MemoCalls` proofs compare eight memoized rule entries in
expressions, patterns and targets. They prove depth exhaustion with no
table condition. At positive depth, `Ready` requires a saved match or miss,
or a rule in `Growth.Supported`. The two primary rules use `left_recursive`,
and the other six use `memoized`. Both expose the same pair of guarantees.
For a supported fresh call, `resolve_call` also follows dispatch errors,
matches and misses through the ordinary cache protocol.

`linked/Bypass.antt` covers `parse_simple_stmt`, `parse_star_expression`,
`parse_strings` and `parse_star_target`, which skip the memo table on a
fast path. The native test and the extracted one agree on every parser
state. The fast path compares the direct call. The other path uses the
saved or fresh result of the memo table.

`linked/OperandMemo.antt` additionally covers fresh entries for
`parse_bitwise_or` and `parse_star_expression`. An unknown entry
requires the corresponding raw rule's operand conditions at the
decremented depth. Saved results bypass those conditions.

`linked/FreshMemo.antt` takes the raw rule's input condition and
requires it only on an unknown entry. `linked/Disjunction.antt`
uses this for `parse_disjunction`. The conditional body descends
directly into the same raw rule without consulting or updating
the disjunction cache itself.

`linked/Conditional.antt` follows the body, the test after `if`
and the alternative after `else`. Missing keywords and unmatched
suffixes return the original body with the latest parser state.
A child error propagates immediately. Only a complete conditional
allocates an `IfExp` node.

`linked/LambdaExpr.antt` follows `expression_full` into `parse_lambdef`
only after a conditional miss. The lambda keyword test works at
any depth. After that keyword, the current parameter proof requires
at most one remaining depth unit.

`linked/ExpressionEntry.antt` covers the expression cache and
`expression_raw`, including the closing delimiter shortcut. An
eligible primary call spends 14 depth units. A hit at an expression
boundary bypasses the full parser. A miss or a hit before a boundary
restarts the full parser at the original position and depth with the
primary call's final state. A primary error propagates immediately.
The shortcut accepts fresh primary results under the growth
condition. `linked/SliceInput.antt` expresses the slice conditions
in terms of a child expression condition. Each shortcut can thus
reach a subscript containing another expression, including another
shortcut. The range, named expression and starred item paths use
the same child index. This index decreases on nested expressions
and leaves the runtime depth budget unchanged.

`ExpressionEntry.roll` lets the alternative of a conditional and
the body of a lambda use the same expression proof recursively.
Index zero covers depth exhaustion. Each successor follows another
expression call, including an unknown cache entry, subject to the
child rules' conditions. The index occurs only in proofs.

`linked/ExpressionReady.antt` proves these conditions for every source,
parser state and position. The induction on the index shows that the
condition at index n holds for each budget below n. Every recursive
call spends budget, so the successor of the budget is always enough.
`linked/WholeCalls.antt` applies this to `parse_primary`,
`parse_t_primary`, `parse_bitwise_or` and `parse_expression`. Their
`whole` contracts have no condition on the memo table or the tokens.

`linked/SimpleReady.antt`, `linked/ParameterReady.antt` and
`linked/PatternReady.antt` do the same for simple statements,
parameter lists and match patterns. The pattern levels follow the
same induction on the budget. `linked/CompoundReady.antt` proves the
conditions of each compound statement from those of the statements in
its body, then of a whole file for any source and any token stream.
`linked/WholeFile.antt` uses it to state `parse` and `parse_checked`
without grammar conditions.

`linked/Edges.antt` and the generated `EdgeRules` check ten rules
that consume one token before trying their child. These include
annotations, defaults, function returns, raise causes and assert
messages. The child condition applies only after a matching prefix.
Three other rules reject a following comma or walrus operator while
retaining the child's state. The original single-slice proof covers
depth exhaustion on entry to `parse_slice`.

`linked/SliceBounds.antt` follows a slice range from the optional
lower expression to the final node. An omitted bound keeps its
starting position and the parser state after the miss. Only a
colon starts the upper bound. Only a second colon starts the step.
Each expression uses the recursive condition at its actual position
and state. Errors from any of the three calls propagate immediately.

`linked/SliceChoice.antt` adds a recursive proof for single slices.
A missing colon retries the named expression at the original position
in the state left by the range parser. A comma rejects a single
slice even if the child succeeded. For each item of a tuple the
slice alternative comes before the starred expression. The latter
uses the expression rule after the star and allocates only on a hit.

The `parse_slices` proof in `linked/Tuples.antt` tries a single
slice before collecting a tuple. The second attempt starts at the
original position with the state left by the first. Both slice and
ordinary expression tuples use the separated loop, consume an
optional trailing comma and store their elements before allocating
the tuple. Only `expressions_tuple` requires progress after its
first item. A single slice followed by a comma can form a tuple.

The proof for `parse_expressions` in `linked/ExpressionList.antt`
tries an ordinary tuple, then a singleton with a trailing comma,
then a bare expression. Each retry uses the original position and
the preceding parser's final state. The singleton proof checks
the comma before allocating its element list and includes that
comma in the final node range.

`linked/StarEntry.antt` follows a fresh star expression through
memo dispatch, including the bitwise operand after a star and
the ordinary expression retry after a miss. The separated loop
uses this proof for every comma followed by another star expression.

`linked/StarList.antt` proves that `parse_star_expressions`
returns the first hit unchanged when no comma follows. With a
comma the rule starts the tuple at the original position, even
if the next item misses. It consumes an optional trailing comma
before storing the list and finishing the tuple.

`linked/OptionalNode.antt` connects the list proof to
`expression_statement`, `parse_return_stmt` and `yield_value`.
A missing expression after the keyword gives a node with no value
ending just after the keyword. A bare expression statement needs a
hit. All three keep the parser state left by the child.

`linked/NamedExpr.antt` checks the name and walrus tokens before
parsing the right-hand expression. Only a successful child reaches
the target allocation and named expression node. Generator elements
and named expressions both retry the ordinary expression rule on a
miss. Pattern guards and starred named expressions use this choice.

`linked/ArgumentInput.antt` fixes the expression level for positional,
named and unpacked arguments. The keyword loop uses the same level
after each comma and follows the state of each advancing hit.

`linked/ArgumentItem.antt` compares positional argument selection.
The starred form has priority. On a miss, an assignment expression
precedes a plain expression. The plain expression must not end just
before `:=`. A following `=` leaves the argument for the keyword
parser. Both retries use the original cursor in the returned state.

`linked/KeywordArgument.antt` compares the two keyword item modes.
Both try a name and equals sign first. A successful value expression
uses the name token in the returned parser to build the keyword.
On a miss the first mode permits a starred expression, the second
a double star followed by an expression with no keyword name.
A missing comma stops the separated rule before either mode runs.

`linked/KeywordLoop.antt` compares `add_keyword_item` and
`repeat_keywords`. After a comma, an advancing hit tests the first
token of the item in the returned parser. A star appends to the
starred list. Other tokens append to the keyword list. The proof
tracks the order and capacity of the selected list, preserves the
other list and propagates the final parser even on a miss or error.

`linked/KeywordGather.antt` compares `keyword_gather` and
`keywords_only`. The first hit starts both lists empty and inserts
the first node at the original position. The comma loop starts at
that hit's end in the updated parser. The result carries both lists
and the loop's final cursor. A first miss skips insertion and the loop.

`linked/KeywordTail.antt` compares `double_starred_after`.
Without a comma it returns the first pair and end immediately.
A comma starts the second group in double-star mode. If that
attempt misses, the first pair and end survive in the returned
parser. A hit extends each list separately and uses the second
group's end. An error propagates without extending either list.

`linked/KeywordChoice.antt` compares `starred_then_double_starred`,
`parse_kwargs` and `trailing_keywords`. A miss in the first group
starts the second mode at the original position, using the parser
returned by that miss. A hit instead tries a second group at the
first group's end. The comma and depth guards apply before entry.

`linked/PositionalArguments.antt` compares `positional_arguments`
and `parse_args`. After the first positional item, the comma loop
runs before the trailing keyword group. A hit appends the starred
nodes to the positional list and returns the keyword list separately.
A miss preserves the positional end and returns an empty keyword
list. Only a miss on the first item retries the keyword parser at
the original position.

`linked/CallArguments.antt` compares `parse_arguments`. An immediate
`)` skips the child only above depth 32. Otherwise a successful
`parse_args` may consume one trailing comma and must see `)` at the
resulting position. The caller still owns that delimiter. The proof
retains the child parser on a missing delimiter and preserves errors.
`linked/CallInput.antt` expresses this condition in terms of a child
expression parser. The positional and keyword loops share that
parser. The argument proof uses the condition instantiated at the
requested expression level, including both keyword modes.

`linked/OptionalChild.antt` handles an optional child followed by
another parser. A miss supplies the default value and original
position but keeps the returned state. A hit supplies its value and
end position. `linked/ClassArguments.antt` uses it for the bases
and keywords in a class header. A miss on `parse_arguments` leaves
both lists empty. The outer rule consumes the closing `)` and
preserves a child error.

`linked/DefinitionName.antt` reads the name token after a definition
keyword and keeps its byte range across optional type parameters.
`linked/ClassHeader.antt` then compares `class_with_decorators` through
its optional base list, colon, block and `finish_class`. The class
span starts at the keyword. Decorators are passed through separately.
The argument parser and nested block retain their input conditions.

`linked/Definitions.antt` compares `parse_function_def`,
`parse_class_def` and both raw rules. A raw rule supplies an
empty decorator slice. A decorator hit starts the corresponding
header at its end, consuming one more depth unit. A miss retries
the raw rule at the original position in the parser returned by
`parse_decorators`.

`linked/FunctionFinish.antt` compares `finish_function` on both
function kinds. It uses the supplied parameters or builds empty
arguments at the position just inside the opening parenthesis.
It stores the body, decorators and type parameters in order. Each
allocation failure stops before the next write, and a successful
function keeps the name, span and optional return annotation.

`linked/FunctionTail.antt` follows the optional return annotation
through the required colon. The type-comment parser can signal a
depth error before block parsing starts. Only a block hit reaches
`finish_function`, with the original definition start, parameter
position and decorators and the end returned by that block.

`linked/ParameterName.antt` compares `parse_param` and
`parse_param_star_annotation`. Both check the name before trying
the annotation and keep its token index valid across that call.
An absent ordinary annotation still builds a parameter at the end
of the name. The starred rule requires an annotation hit.

`linked/ParameterFollow.antt` compares the ordinary and starred
parameter rules without defaults. Each tries a comma first, then
retries at the original position on a miss to test `)`. A comma
advances by one. The closing parenthesis stays available to the
caller. `parse_kwds` uses the ordinary rule after `**`.

`linked/ParameterDefault.antt` compares the required and optional
default rules. A missing default rejects the required form. The
optional form tests the delimiter at the parameter end and records
`None` for the value. Both construct the name and value pair only
after the delimiter test succeeds.

`linked/LambdaDefault.antt` uses the same default rules after
`parse_lambda_param`. A lambda tries a comma first, then a colon.
The comma advances the cursor. A colon stays in place for the body.
The comparison assumes the expression input at each default.

`linked/ParameterRun.antt` compares `repeat_param_no_default` from
any initial sequence. The loop appends a node only on a hit that
advances. A miss or a nonadvancing hit returns the existing list
in the parser state left by that attempt. Each advancing step
carries the annotation conditions to the next position.

`linked/DefaultRun.antt` compares the two loops that collect
name and default pairs. Each step uses the corresponding rule for
required or optional values. The proof preserves pair order and
the last parser state, including on an error or a stalled read.

The generated `LambdaRun.antt` specializes the same loop proof
to the lambda grammar's distinct `PairSequence` records. It uses
the two lambda entry equations to unfold the recursive calls and
checks the corresponding lambda default rule at each position.

`linked/ParameterSlash.antt` compares positional-only parameters.
The plain form requires a nonempty plain group. The defaulted
form requires the second group to advance from the first group's
end. Both retry the closing parenthesis form at the original
position with the state left by the comma attempt.

`linked/LambdaGroups.antt` compares `parse_lambda_slash_with_default`.
The defaulted group must advance beyond the plain group. The parser
then reads `/` and tests a comma or a colon before combining the two
lists. The colon attempt starts with the state left by a comma miss.

`linked/LambdaStar.antt` compares the lambda star forms with the
lambda child rules. `linked/LambdaReady.antt` proves the conditions of
the lambda parameter rules from the condition on their default values.

`linked/ParameterStar.antt` compares the named and bare star forms.
After a named argument the keyword-only group may be empty.
After `*,` it must advance. The optional double-star argument
preserves the current offset on a miss.

`linked/ParameterTail.antt` compares the ordered star alternatives,
the optional star group and the full tail of defaulted and
keyword-only parameters. Each retry starts at the same token
with the state returned by the preceding attempt.

`linked/ParameterParts.antt` compares the five alternatives of
`parameters_full` in order. Each sends the original start, the
last consumed position and the assembled argument parts to
`finish_parameters`. Only the star-only form starts with
`empty_parts` and replaces its star group.

`linked/ParameterEntry.antt` compares `parse_params` through both
depth checks. With more than 64 units left, the body tries the
plain and defaulted groups with one less unit. A slash after
either group or an empty prefix restarts the full alternatives
at the original position and budget, keeping the parser state
from the probe. A usable prefix goes directly to `shared_end`.

`linked/FunctionParameters.antt` connects `parse_params` to the
function header. A miss permits empty parentheses and records the
position immediately after the opening parenthesis. The function
tail runs only after a closing parenthesis.

`linked/FunctionHeader.antt` compares the header of a decorated
or undecorated function. An initial `async` advances the keyword
test without changing the start of the definition. The name
range, type parameters and decorator list reach the same
parameter parser for both forms.

`linked/YieldExpr.antt` uses the same two-token test as assignment
expressions. Only `yield from` starts the required expression two
tokens later. A miss retries the optional yield value at the
original position. Yield statements wrap the result, while groups
and annotated assignments retry their respective alternatives when
the yield expression misses.

`linked/Edges.antt` also handles a required final token.
A hit on the enclosed rule still gives a miss if that token is
absent. Otherwise the rule returns the same node ID and advances
by one token. The generator uses this for groups, decorators,
class heads, group patterns and parenthesized assignment and
deletion targets. Patterns still require the child depth bound
and the two target groups use the indexed proofs below.

`linked/StatementSuffix.antt` follows a required first expression
with an optional assertion message or exception cause. A missing
suffix leaves the end at the first expression. An error in either
child propagates. Only a miss can retry the bare `raise` alternative.

`linked/KeywordCases.antt` follows all eleven keyword alternatives in
order. It extends the existing keyword proof to `return`, `raise`,
`yield` and `assert` under the corresponding expression conditions.
Only a matching keyword requires the child proof. A miss restores
the position while keeping the new parser state.

`linked/DeleteStmt.antt` connects `del` to the same dispatch.
It checks for a semicolon or newline after the targets before
storing the list and building the deletion node. Each target
call requires an exhausted budget or an existing memo result.

`linked/CommaLoop.antt` proves that testing a token before calling
an item parser has the same effect as repeating a rule that includes
that token. The invariant relates the accumulated items and the
current position to the original sequence. A missing prefix, a miss
or a nonadvancing hit stops the loop. Comprehension filters test
`if` before reading a disjunction. The five comma loops use their
respective child conditions for deletion targets, starred targets,
starred named expressions and the two pattern forms.
`linked/CommaLists.antt` connects each first item to its loop.
It supplies the starred expression condition to the generic loop,
so comprehension filters can use the loop without importing the
expression entry point. A miss returns no list and a hit seeds the
sequence with one item.
Four rules consume an optional trailing comma. Positional patterns
leave it for the enclosing class pattern.

`linked/TargetLoop.antt` carries the target nesting index through
the first item and every iteration in deletion lists and starred
list targets. Index zero recovers the cached case. A positive
index also follows a fresh lookup. The number of commas is
independent of this index.

`linked/TargetList.antt` follows `parse_star_targets` through the
single-target test and the tuple alternative. The tuple retries at
the original position with the state from the single-target miss.
It collects comma-separated targets and builds a tuple in the store
context. The single target, tuple head and comma loop use the same
nesting index for cached and fresh entries. The deletion statement
uses the deletion list condition at the position after `del` and
requires no list condition when the keyword is absent.

`linked/TargetSequence.antt` compares the parenthesized tuple target
with its two alternatives. If the comma loop ends where the first
target ended, the first alternative misses. The second requires a
comma and builds a singleton. Both attempts use the same target
nesting index, including when a fresh lookup is needed after a
miss. The enclosing tuple checks the closing
parenthesis before storing any list.

`linked/TargetAtom.antt` selects the name action first for assignment
and deletion targets. A name needs no assumptions about nested
targets. Other tokens take the parenthesized, tuple and list rules
in order, passing the state from each miss to the next attempt.
The generated `TargetDisplay` proofs use the same nesting index
for every item of a tuple or list. Store displays admit starred
targets and deletion displays use the deletion rule. Nested displays
decrease the index on a fresh recursive call. An empty display
can still match without a successful item.

`linked/TargetLookahead.antt` connects the first round of a target
primary to the atom proof. On a hit it tests the next token at the
atom's end. A positive result keeps the original hit. A negative
result turns it into a miss. Both outcomes and errors use the
state returned by the lookahead call.

`linked/TargetAttribute.antt` follows a target primary through a dot
and a name when the recursive lookup is available. Another suffix
keeps the attribute in load context. A final attribute instead takes
the caller's context. Both branches read the name range from the
token vector after lookahead and stop on a lookup or lookahead error.

`linked/TargetSubscript.antt` shares the opening bracket and slice
proof with expression subscripts. Given a ready target lookup and
the slice input condition at the opening bracket, it checks the
closing bracket before lookahead. Another suffix keeps a load.
Otherwise the final subscript gets the caller's context.

`linked/TargetCalls.antt` follows the target dispatch through
attribute, subscript, generator, call and atom in order. Each miss
passes its state to the next choice. Both call forms must pass
the target lookahead before allocation.

`linked/CallRest.antt` follows a target call through both parentheses.
An argument miss supplies two empty lists and the position just
after the opening token. A hit supplies both lists and its end.
Either way, the closing token is tested in the returned state.
A successful lookahead at the next position allows both lists
to be stored and the call node to be finished at that position.

`linked/TargetGrowth.antt` connects `parse_t_primary` to the same
growth loop as expression primaries. A fresh entry starts with
the target atom when the remaining budget is positive. Each later
round uses the target dispatch. `linked/TargetStart.antt` supplies
the same expression index to displays, intermediate subscripts
and the final subscript. `GuardedGrowth.map_tail` carries both
entry and dispatch conditions through each advancing iteration
after the memo write and early stop test. A cache hit skips the loop.

`linked/TargetFinal.antt` uses that entry for both final suffixes.
After an attribute miss it retries the subscript at the original
position in the new state. Both calls carry the same store or
delete context. The single member rule ends there. The two raw
target rules try their respective atoms after a second miss.
Parenthesized store and delete targets use the cached lookup at
index zero. Each higher index also permits a fresh lookup when
the corresponding raw target condition holds at the preceding
index. This allows nested groups without assuming that each inner
target already has a memo entry.

`ExpressionEntry.layers` builds the expression and three target
conditions together. `linked/TargetInput.antt` uses the preceding
expression level for every target primary and subscript. A tuple
or list target reuses its element condition across the comma loop.
The proof of `parse_star_targets` checks the resulting condition
against the actual ordered choice of a single target and a tuple.
Comprehension elements and targets take their conditions from the
same level.

`linked/SingleTarget.antt` retries a name or parenthesized target
only after the member rule misses. A group needs both delimiters.
The inner target supplies the node ID and the outer hit ends just
after the closing parenthesis. Each group consumes a proof step
and the inner parser checks its own depth budget.

`linked/Annotation.antt` uses that group proof for a parenthesized
assignment target. The optional value reads the right-hand side
only after `=`. A miss keeps the position of the equals sign and
the state left by the attempted parse. An error propagates.

`linked/AnnotatedName.antt` requires a name followed by a colon
before parsing the annotation. It reads the optional value at the
annotation's end and only then stores the name. The final statement
has `simple = 1` and ends at the position returned by that read.

`linked/AnnotatedTarget.antt` tries a parenthesized target first.
Only a miss passes the resulting state to the attribute or subscript
rule at the original position. A colon must follow the target.
The statement keeps the target node and sets `simple = 0`.

`linked/Augmented.antt` reads an operator at the end of the single
target and starts the right-hand side at the operator's end.
The proof carries the actual operator into `AugAssign` and propagates
a miss or an error from each of the three calls.

`linked/AssignmentScan.antt` follows the assignment lookahead on
every token vector. A budget of 600 or less disables the shortcut.
Otherwise a newline before any marker within offsets 0 through 32
allows the parser to skip assignment. Reaching the end of the vector
or the distance limit without that newline leaves assignment enabled.

`linked/AssignedTargets.antt` follows a chain of assignments.
When the scan allows a target attempt, only a hit followed by
`=` appends a node and advances past the equals sign. Both a miss
and a missing equals sign return the previous sequence with the
state left by the attempt. The entry condition covers the target
calls reached along the chain.

`linked/ChainedAssignment.antt` starts with an empty target list.
If the loop advances, the right-hand side starts at its final cursor.
A further `=` after the value causes a miss. Otherwise the parser
stores the targets in source order and uses the end of the value for
the `Assign` span. The proof requires the target and value entry
conditions at their respective calls.

`linked/Assignment.antt` connects `parse_assignment` to the scan
and `assignment_full`. Only the full path spends depth. It tries
annotated names, other annotated targets, chained assignments and
augmented assignments in order. A miss passes the resulting state
to the next alternative at the original position. The entry
conditions apply only to alternatives reached along this path.

`linked/StarredParameter.antt` follows `*Ts` and `**P` through the
name test and the respective starred or ordinary default. A missing
default leaves the end just after the name. The name spans one token
and the parameter spans the prefix through the end of the default.
The expression entry condition applies only after the equals sign.

`linked/TypeVariable.antt` reads the optional bound and default in
order. The default starts at the end of the bound on a hit and just
after the name on a miss, in the state returned by the bound parser.
`parse_type_param` tries a variable, a tuple and a parameter spec in
order after the depth check. Only a miss calls the next alternative.

`linked/TypeParameters.antt` follows the first parameter through the
`CommaTypeParam` loop. A successful sequence includes an optional
trailing comma. The enclosing rule requires both brackets and at
least one parameter. It keeps the state left by a missing sequence
or closing bracket and propagates errors from either parsing step.

`linked/TypeAlias.antt` checks the four bytes of `type` and the
following name. It reads optional parameters, then requires `=` and
an expression before storing the name, parameter list and alias node.
The proof assumes the child entry conditions at the calls reached.

`linked/StarredTarget.antt` consumes one star and rejects a second
before calling the child. A hit builds a store node spanning from
the first star to the child end. A miss retries the unstarred rule
in the state returned by the first attempt. Each recursive step
uses a smaller proof index. `linked/TargetMemo.antt` follows all
three keys through the depth check, lookup, dispatch and save.
Only a fresh entry requires the corresponding raw rule's input
condition. An error skips the save.

`linked/SequenceFront.antt` follows a required first comma in tuple
expressions and open sequence patterns. An absent tail gives a
singleton ending just after the comma. A matching tail keeps its
end and receives the first node at the front. Errors from either
child still propagate.

`linked/MatchSubject.antt` compares `parse_subject_expr` using
the same comma and list proof as tuple displays. A trailing comma
alone makes a tuple. The node spans the subject through the last
item or trailing comma. A miss retries the named expression at the
original position with the updated parser. Errors propagate without
retrying. The expression and comma loop keep their input conditions.

`linked/Display.antt` checks both delimiters and the list write for
tuple, list and set expressions, bracketed and parenthesized sequence
patterns, deletion tuples and lists, and list assignment targets.
An empty display starts the closing check just after its opener.
The set rule requires an element. A missing closer never stores a
list. On success the context and the end after the closing delimiter
agree with the extracted action.

`linked/AtomGate.antt` defines the common string opening test.
Each of the three delimiter helpers returns a miss without
changing the state when its opening delimiter is absent.

`linked/StringEntry.antt` compares `atom_strings` and `literal_strings`
at each of the three openers. Both accept the ordinary run condition
or a proof for the complete `parse_strings` path at that cursor.
The display and literal expression proofs can therefore use nested
fields on an empty cache. The basic atom proof keeps its original
token condition.

`linked/DisplayChoice.antt` follows a matching parenthesis or square
bracket through `parse_atom` and the first primary round. The tuple
rule precedes a group, and a list precedes a list comprehension.
Only a miss requires the next alternative at the updated state.
After a group or list misses, the generator or list comprehension
can succeed, miss or return an error. Both use the preceding
expression and target level when reached from a nested display.
A matching brace remains outside this atom contract. Sequence
patterns try brackets before parentheses.

`linked/Opening.antt` and the generated `OpenRules` compare the
nine enclosed expression rules and the grouped pattern directly
with their extracted bodies at zero depth or with no opening
delimiter. They also exclude a successful match in either case.

`linked/Atom.antt` follows the first primary round through
`parse_atom`. It links names, the three singleton constants, numbers
and ellipses, including allocation errors, misses and depth failures.
The same string and delimiter conditions apply after descent.

`linked/StopGrowth.antt` checks the stopping decision for every rule,
position and candidate end. Only a primary expression with an end
different from the start can stop early. A following dot, opening
parenthesis or opening square bracket keeps the loop going.

`linked/GrowthStep.antt` unfolds one iteration of the extracted
`grow` loop given the cache write, stopping test and selected child
return. Only the initial position with a positive budget selects
`first_round`. A strictly longer match starts a new iteration with
that match. A miss or shorter or equal match returns the prior best
with the child's updated state. An error keeps that state as well.

`linked/Growth.antt` takes the set of memoized rules as a parameter.
The unconditional proof uses only dotted names and attributes.
It equates the initial call with the remaining loop at the current
state, best match and end. The native loop supplies the write, test
and selected child contracts on each iteration. The existing measure
decreases when the end advances.

`linked/GuardedGrowth.antt` checks the child conditions at each
iteration after the memo write and the stop test. A longer match
requires the next condition at its new end and updated state. The
primary instance covers the first atom and subsequent attribute
rounds, including stops, errors and nonadvancing results.

`linked/PrimaryRaw.antt` uses the same attribute action as pattern
parsing. After an attribute miss, `linked/PrimaryTail.antt` follows
the generator call, ordinary call and subscript in order. Each
child needs a cached primary or zero depth. On a primary match
the generator rule can consume a comprehension. If every
alternative misses, the fallback uses the atom condition in
the last parser state.

`linked/Invoke.antt` follows the ordinary call through the
argument cache. On a hit it stores the literal one-element
argument slice and empty keywords. On a miss it uses
`linked/CallRest.antt` and checks the closing parenthesis
in the state returned by the argument parser. Both paths
advance past the closing parenthesis after the two writes.
At index zero the call condition excludes an opening parenthesis.
At each positive index the ordinary call uses the preceding
expression level for its argument list.

`linked/GeneratorCall.antt` compares `call_with_generator` and
`t_primary_generator` at each comprehension level. After a match,
the target version checks for another suffix before storing either
list. Both versions store the singleton argument before the empty
keywords, propagate each allocation failure and finish the call
at the end returned by the generator. Index zero recovers the
absent-parenthesis case. Positive levels of both primary parsers
use the preceding expression and target level for the generator
and retain it through recursive growth.

`linked/Subscript.antt` follows a matching opening square bracket
through `parse_slices` and checks the closing bracket in the
resulting state. Only a hit followed by the closing bracket
allocates the subscript node. Index zero keeps the absent-bracket
condition. Each successor uses the corresponding slice proof.
The raw primary and memo dispatch proofs accept either case.
`linked/IndexGrowth.antt` carries the same index through every
iteration of the primary loop, then through `left_recursive` and
`parse_primary`. This permits successive attribute, call and
subscript rounds under the conditions at each updated state.
The opening atom and the final atom fallback both accept the display
conditions for tuples, groups, lists, dictionaries and sets.
Induction on the remaining
rounds proves that the earlier restriction to non-delimiters suffices
for this broader comparison as well.

`linked/DictPair.antt` compares a dictionary entry with its
optional key, value and ending position. A key must be followed
by a colon before the second expression runs. A double star
instead takes a bitwise-or operand and produces an absent key.
A comma starts another entry in the current parser state.

`linked/DictGather.antt` starts the two vectors from the first
entry and applies the pair loop to each comma. Only an advancing
hit appends to both vectors. A miss or nonadvancing hit returns
the current sequence in the state left by the child. After a
successful loop the parser consumes one optional trailing comma.

`linked/DictDisplay.antt` compares `parse_dict` at each expression
level. A missing first entry supplies two empty vectors and the
position after the opening brace. The parser checks the closing
brace before storing the optional keys, then the values. Either
allocation can fail before the dictionary node is built.

For `parse_dictcomp`, `linked/Comprehension.antt` requires a
present key before the first clause. The closing brace gates
allocation of the generators. The resulting node keeps both
expressions from the initial pair.

`linked/DisplayInput.antt` gives the expression shortcut a recursive
condition for tuples, lists, groups, dictionaries and sets. Their elements and
slice bounds can themselves contain displays. Each descent into an
element uses the previous expression index. The comma loop retains
that index while advancing through the remaining elements. A group
tries `yield from` and ordinary `yield` before a named expression,
using the parser state after each miss. An opening brace tries
a dictionary, a set, a dictionary comprehension and a set
comprehension in that order. Each retry uses the state left
by the preceding miss at the same opening token.

`linked/PrimaryEntry.antt` connects `parse_primary` to that loop.
Only a fresh entry after descent requires the growth condition.
Saved matches, cached misses and depth exhaustion retain the previous
contract. Both the expression shortcut and the two alternatives of
`await_primary_raw` can use the fresh path.

`linked/Dotted.antt` supplies the child lemmas for dotted names.
It checks the dot before advancing to look for the following name.
An extension that misses falls back to the first name in the state
left by the extension. The dispatch and first-round lemmas route
`DottedName` to that choice. The outer rule checks depth before
consulting the cache and starts growth on an unknown entry. Rattle
checks the seven recursive calls together. Returning from the extension
to the outer rule spends depth before another lookup can begin.

`linked/Attribute.antt` checks the mutually recursive `parse_attr`,
`attr_raw` and `parse_name_or_attr` calls through the same loop.
When an attribute misses, the fallback tries a single name with
the parser state left by the miss. A dot followed by a name extends
the base expression. The new attribute records the base node ID,
the exact range of that name token and the load context.

`parse_value_pattern` wraps an attribute in a `MatchValue` node
unless the next token is a dot, opening parenthesis or equals
sign. The proof shares this three-token test with capture targets.
A miss keeps the state returned by the attribute parser.

`tools/native_cases.py` generates 62 cases for 11 functions that select
separators, operators, comparison tokens and literal kinds. For each
constructor AnTT checks that the extracted computation returns the
specified value. Rattle proves that the native match produces its
projection. This includes the absence of a second comparison token.

`linked/Computation.antt` recovers the returned value and its postcondition
from an extracted weakest precondition proof. The proof rules out
divergence and effects. The native `is_layout` and `is_significant`
contracts use this result with the ported parser theorems and check
the projections on all 99 token kinds.

`linked/Inputs.antt` proves that projecting a list commutes with the
significant token filter. By induction on that list it drops comments,
nonlogical newlines and the byte order mark. Each retained token keeps
its kind, byte range and place in the sequence. The native
`significant_tokens` loop and the extracted computation then give the
same list for every input slice. The `ends_with_end_of_file` proof
compares the native last-index test with the specification's last
element. The empty slice returns false. On a nonempty slice the
answer depends only on the last token's kind.

`linked/Storage.antt` proves that `empty_row` initializes both slots
with the reserved 32-bit values and sets the extra index to zero.
For every representable count, `empty_memo` returns that many copies
of the same row and an empty overflow vector. The proof uses the
extracted clone theorem and composes successful calls, including the
division by four used to reserve space.

`linked/Setup.antt` combines these results for `start_parser` on every
input slice. Above 1,431,655,765 significant tokens it returns
`TooLarge`. At or below that limit, a missing end marker gives
`InvalidSyntax` at byte zero. Otherwise the proof identifies the
entire initial state, including the filtered tokens, empty arena and
memo table. The count limit also bounds the allocation calculation
`count + count / 8` on both modeled word sizes.

`linked/ByteTests.antt` connects `byte_at` at every offset, including
the zero fallback past the end, to the extracted byte read. It also
connects nine byte predicates and `in_radix` in all four bases. An
induction proves that equality of two Boolean tables implies agreement
at every index below the table length. AnTT evaluates each comparison
over all 256 bytes. The extracted postconditions supply the other half
of each proof, including the actual returned Boolean.

`linked/RadixDigits.antt` and `linked/NumberGroups.antt` compare
`scan_radix` and `scan_groups` with the extracted loops in binary,
octal, decimal and hexadecimal. The proof covers every starting
position through EOF. An underscore extends a group only when the
next byte is a digit in that base. Otherwise both versions of
`scan_groups` report `UnexpectedByte` at the underscore.

`linked/NumberWords.antt` checks the four calls that decide whether a
number may end at a given offset through EOF. The prefixes `if`, `in`
and `is` suffice on their own. The words `and`, `else`, `for`, `not`
and `or` also need a boundary. For example, `1ifx` may end before
`ifx`, while `1andx` reports `UnexpectedByte` at byte one.

`linked/NumberTail.antt` proves that `skip_byte` advances exactly once
on a match and stays put at or beyond EOF, even for a zero key.
It relates `only_zeros` to the extracted scan of zeros and underscores
and follows the optional `j` or `J` through the final boundary check.

`linked/NumberFloat.antt` follows a fraction through its optional digits
and exponent. With no exponent digits, `1e` checks the boundary at
the `e`, while `1e+` fails after the sign. `linked/NumberTry.antt`
passes successful group ends to the next reader and propagates the
original error unchanged when a digit group fails.

`linked/NumberBase.antt` covers both decimal and prefixed readers.
The decimal reader rejects `00_1` at its start but admits the same
digits before a float or imaginary suffix. The prefixed reader checks
the first digit after an optional underscore, scans the remaining
groups, and rejects an out-of-base decimal digit at its own offset.

`linked/NumberStart.antt` connects `lex_number` to the extracted reader
at every in-bounds start. A dot goes straight to the fraction reader.
Only a leading zero triggers the radix lookup. A recognized prefix
proves that the second byte exists before the cursor advances by two.

`linked/ByteCases.antt` handles functions with a single byte input by
checking the extracted computation directly. For each of the 256 byte
values, `tools/native_bytes.py` supplies a candidate result. AnTT checks
both that the computation returns it and that it projects to the native
answer. The proof covers blanks, UTF-8 continuation bytes, letters,
braces, hexadecimal digits in the checker, radix prefixes, string prefix
bits, literal kinds and interpolation modes. The last two include every
invalid prefix and the exact raw flag for each interpolation mode.

`linked/OperatorTail.antt` and the generated `SymbolTable` compare
`operator` with the extracted reader on every triple of bytes. The
table checks all 256 first bytes. Sixteen select one of 38 spellings,
including the arrow, ellipsis and doubled operators with a possible
trailing equals sign. The proof compares both token kind and width.
The other first bytes return no match. The lexer handles brackets,
colons and exclamation marks separately.

`linked/OperatorScan.antt` checks `lex_operator` for all 256 first bytes.
When the extracted call returns, the native state and result agree,
including inside a replacement field. The ordinary branch reads two
lookahead bytes, using zero beyond the source. A match emits the
selected token and advances by its width. A miss leaves the lexer
unchanged and reports `UnexpectedByte` at the original position. Neither
case changes the interpolation stack.

`linked/PrefixScan.antt` proves that `scan_prefix` returns the same
stopping offset and bit mask as the extracted loop. It compares each
letter, the test for an already seen bit and the update of the mask.
The AND and OR proofs compare individual bits at every index. An
unrecognized letter or a repeated flag stops the scan without consuming
that byte. Starting at or beyond EOF returns the start and a zero mask.

`linked/StringCharacter.antt` connects `character_end` and
`skip_character` to the translated string scanner. CRLF consumes two
bytes. Text literals decode a non-ASCII scalar while bytes literals
reject it. An invalid character points to its own byte, including
after a backslash. A final backslash points to the opening quote.

`linked/StringLoop.antt` tracks the opening byte and the cursor of
the translated loop at each native iteration. `linked/SingleQuote.antt`
uses that invariant for `scan_single`. Only the matching quote ends
the token. An unescaped line break or EOF reports the opening byte,
and character errors retain the exact error returned by the reader.

`linked/TripleQuote.antt` uses the same loop invariant with a start
three bytes past the opening position and adds the scan window. While the
cursor is at or past the window, `linked/TripleBlock.antt` compares the test
for a block of 16 plain bytes with the extracted one. A plain block moves
the cursor by 16. A failed test moves only the window, so the bytes of that
block are read one character at a time. `linked/PlainBlock.antt` follows the
loop that tests the block. Outside a plain block the proof checks both
lookahead bytes against the original quote. If either differs, the character
reader starts at the first byte of the attempted match. A match returns the
offset after all three bytes.

`linked/StringRead.antt` connects `lex_string` to both loops. An
invalid prefix reports the start of the token, which can precede
the quote. A valid prefix selects the literal kind and the two
lookahead bytes select the width. The result retains the exact end
offset or the scanner's error, including the opening quote offset
for an unterminated body.

`linked/QuoteStart.antt` follows `lex_string_start` through the
nesting limit, quote lookahead, context save and token emission.
At 149 live contexts it reports the token start without changing
the lexer. Otherwise it records the quote, width, raw flag, opening
offset and bracket depth, then emits the corresponding f-string or
t-string start token.

`linked/Quoted.antt` follows the prefix classification in `lex_quoted`
for every byte. An interpolation passes the mode and raw flag to
`lex_string_start`. Ordinary literals and numbers share the same
proof that a successful scan emits one token of the chosen kind and
a failed scan preserves the state and error.

`linked/Trivia.antt` compares `lex_token` for every first byte in
every string context. A bare quote passes a zero prefix. For a
prefix letter, `linked/AsciiName.antt` passes the accumulated flags
and quote offset from `scan_prefix` or resumes the identifier scan.
`lex_code` uses that agreement after indentation and blanks. Only
the separate proof that the context stack stays unchanged needs a
restriction on the next token.

`linked/TextStops.antt` compares the three stopping conditions in
interpolated text. It checks matching one or three quote bytes,
opening a replacement field and closing a format specification.
Doubled opening braces stay in text and resumed specifications.
During a named Unicode escape, only the closing brace test is
suppressed.

`linked/QuoteEnd.antt` compares `lex_string_end` before and after
the closing token is emitted. The token spans one or three bytes.
Dropping the context decrements only the live count and leaves zero
unchanged. A quote in a field or format specification reports the
current position and preserves the entire lexer.

`linked/TextEscape.antt` compares `skip_escape` on all five return
paths. It leaves an escaped brace for the next step. Only a non-raw
backslash followed by `N{` enters a named escape. `TextCursor` and
`ScanTry` preserve character errors and pair each successful offset
with its named-escape flag.

`linked/TextCharacter.antt` compares a complete text step, including
the different error offsets for a newline in text or a field.
A closing brace ends a named escape before the doubled-brace rule
can apply. Either successful brace path clears the named flag.

`linked/TextScan.antt` relates the native `scan_text` loop to the
translated loop at the same byte and with the same named-escape
flag. Each successful character step carries both values into the
next iteration. Stopping returns the current byte position. EOF
reports the opening offset, and a failed character step propagates
its own error.

`linked/LexText.antt` proves that `lex_text` tests for the end of the
string, a new field and the end of a format specification in that
order. Otherwise it scans text, preserving the lexer on error or
zero progress. A successful scan emits the f-string or t-string
middle token up to the exact stop.

`linked/Dispatch.antt` separates the first byte read in the extracted
`lex_token` from the code that handles the byte. The generated
`DispatchTable` proof checks the selected computation for all 256
values. It keeps the original read, including its out-of-bounds
behavior, and distinguishes digits from a dot that needs lookahead.
`linked/Punctuation.antt` compares the extracted `starts_number` with
the native two-byte test, including a final dot at EOF. A dot followed
by a digit takes the number path. For any other dot and for ordinary
punctuation, `linked/Trivia.antt` applies the operator proof to the
actual `lex_token` call, including its error result. For a number,
`linked/NumberToken.antt` follows the cursor through token emission
or returns the scanner error with the original lexer state.
`linked/Exclamation.antt` proves that `!=` always consumes both bytes.
A lone `!` emits an exclamation token only with an active string
context. Outside one it reports `UnexpectedByte` at the mark.
`linked/Colon.antt` follows both paths through `lex_colon`. Outside
an active replacement field, a following equals sign makes `:=` a
single token. At field depth the lexer consumes only the colon and
changes the top context to a format specification, leaving any equals
sign for the next scan.

`linked/BracketMatch.antt` compares the expected closing byte in the
last live slot, including empty and out-of-range stacks.
`linked/Brackets.antt` checks both ways of saving a closer, the limit
of 200 open brackets, and the pop before token emission. A mismatch
or a nesting error leaves the lexer unchanged and identifies the
offending byte.

`linked/ByteTests.antt` also checks all 256 entries of the identifier
continuation table against the extracted lookup theorem.
`linked/Utf8Bytes.antt` connects `payload` on bytes from 128 through 255
and `second_in_range` on all byte pairs. It proves the equivalence of
the four restrictions after E0, ED, F0 and F4 with the native lower
and upper bounds. The byte order mark proof checks all three reads
including the zero default on short input.

`linked/Spelling.antt` proves that both scalar predicates and UTF-8
encoders agree. A multibyte decoding succeeds exactly when the encoded
scalar is a prefix of the remaining bytes. `linked/Widths.antt` uses
that result for `decode_two`, `decode_three` and `decode_four` under
their respective lead byte conditions. Each successful result includes
the exact scalar and width. All six early returns agree on `None`.
`linked/Decode.antt` follows the first byte read through the extracted
dispatch. It uses those three contracts on their respective ranges.
The multibyte decoder returns `None` on all other first bytes, including
ASCII and the zero returned at and beyond EOF.

`linked/RangeSearch.antt` compares the native `in_ranges` binary
search with the extracted function for any table satisfying the
Rust ordering and disjointness conditions. Those conditions imply
the ordering used by the native search. A hit includes both
endpoints of a range. Membership in the extracted list and a
native witness index are equivalent, including for the empty table.

`linked/XidSelection.antt` proves that `xid_start` and `xid_continue`
return exactly the extracted slice contents for every `u32`. The two
proofs use the 15 arrays already read by the extracted ordering and
coverage proofs. AnTT checks each native constant against those rows
and checks all 13 comparisons that choose between slices.

`linked/NameWidth.antt` proves that `start_width` and `continue_width`
return the same byte count as Rust at every in-bounds position.
The ASCII path uses the corresponding byte test. The Unicode path
uses the decoder, obtains the ordering proof for the selected table
and applies the binary search proof. Invalid UTF-8 and valid scalars
outside the selected character class both give zero.

`linked/ScanName.antt` proves that `scan_name` stops at the same byte
offset as the extracted loop for any source and starting position.
The invariant equates the remaining computation at the current position
with the original call. ASCII advances by one byte and Unicode advances
by the decoded width. A non-continuation or a zero width stops before
the current byte. Starting at or beyond EOF leaves the position unchanged.

`linked/LexName.antt` connects `lex_name` to the initial width and the
scan loop. At every in-bounds start it returns the same exclusive end
offset as Rust or the same `UnexpectedByte` error at the starting byte.

`linked/TextStatus.antt` proves that skipping a valid, NUL-free prefix
shifts the first error by the byte length of its UTF-8 encoding.
At the first error, the byte is either a NUL or the start of a suffix
without a valid first scalar. Reaching EOF after a valid prefix means
success.
`linked/TextCheck.antt` uses the extracted `check-text-eq` theorem to
compare the entire result of `check_text`, including the error kind
and byte offset, on any source.

`linked/TokenErrors.antt` follows that result through the first
`?` in `tokenize`. On every source containing a NUL or malformed UTF-8,
the public tokenizer and the extracted computation return the same
error at the same byte. This proof uses no token count or parser depth
assumption.

`linked/TokenStartup.antt` follows the second `?` through `start_state`.
The public tokenizer agrees with the extracted computation on every
failure before the lexer loop, including unsupported encodings. On
successful startup the loop invariant retains the exact initial state
and an equality between the extracted tokenizer and the loop started
in that state. If the initial cursor was already at EOF, the proof
unfolds the loop once and applies the native `finish` contract.
`no_body` therefore compares the entire public result for empty and
BOM-only inputs without an additional capacity assumption. The
remaining case requires a byte after the optional BOM.

`linked/TokenLoop.antt` follows the native tokenizer beyond its
initial state. The loop records a history of successful steps,
including the stack bound and strict progress. On every source,
each extracted return supplies the matching intermediate
state for the next iteration. An error stops the loop with that
error. At EOF the proof calls `finish` on the matched state.
The public contract compares the whole result on every such return.

`linked/NameSource.antt` separately proves that the interpolation
stack stays empty on sources without single or double quotes. The same
test applies inside comments. A successful blank scan inside the file
cannot stop on whitespace or a backslash. No string prefix can lead
to a quote. Each covered step that continues the loop preserves the
live context count and the entire context array. Induction from the
empty stack rules out entry into a format specification at a colon
or a field close at a right brace, even after indentation and blank
scanning.

`linked/BatchLex.antt` relates the inner loop of `batch_step` to the
ordinary loop. A pending step records the state before indentation and
the spaces read since. A token completes the step. At EOF the proof
distinguishes a pending scan of trailing spaces from a step already
completed by the final token. If scanning fails, only the error is
observable. The ordinary and batched cursors can differ in that case.
`linked/BatchPrefix.antt` follows a possible string prefix alongside
the name scan. A quote after the prefix forces the name scan to stop
at that quote, where the fast path already calls the ordinary lexer.

`Whole.tokenize_correct` proves that for every source where twice
the byte count plus two fits in `usize`, either native tokenizer returns
exactly the specification's tokens or error. This includes failed
line joins, malformed UTF-8 and transitions between code and string text.
`linked/Whole.antt` specializes this result to the complete token
streams of `.5`, `1if`, `:` and `:=` and the error offsets of `1_`, `1e+`,
`00_1`, `0x_` and `1andx`. It also checks every token and byte range
of `([{}])`, `''`, `f"x"` and `t"{1}"`, the mismatched closer in `(]`
and the EOF error for `{`.
`Whole.pass_example` specializes the public contract to `pass\n`.
It proves the keyword covers bytes 0 through 3, the newline covers
byte 4 and EOF is at 5. All three tokens survive filtering and match
the vector returned by the extracted tokenizer.
`Whole.pass_implicit` checks `pass` without a final newline,
where the newline has zero width at byte 4. `Whole.pass_comment`
checks `pass #x\r\n`, where the tokenizer retains the comment and
the parser sees a two-byte newline after filtering.

`linked/CommentLines.antt` proves coverage by induction on that
history for any number of comment and blank lines. After an optional
BOM, each nonempty line must start with `#`. The source condition
tests the first byte and the byte following each line ending, if
present. It allows CR, LF and CRLF, arbitrary comment bodies and a
final comment without a line ending. Horizontal padding before a
comment or line ending is outside this condition. The proof keeps
both indentation columns, bracket depth and context depth at zero.
Filtering the tokens emitted by any prefix of the loop gives the
empty list.

`linked/Lexical.antt` uses `tokenize_correct` to obtain a concrete
extracted return for every source where twice the byte count plus
two fits in `usize`. The native result therefore
agrees with `Spec.Lexical.tokens`. The comparison preserves every
token kind and both endpoints of every range, or the error and its
byte offset. Without the size bound, the loop proof still establishes
agreement whenever the extracted computation returns.

For this build, `tools/native_xid.py` regenerates the proofs of 37
Unicode table certificates after checking the original declarations
against the export. It keeps the statements and their unfolding lists.
An application of `Array-make_val` recovers the original pairs from
each of the 15 arrays. For each range test the generated proof uses
`Nat-ble_native` to show that AnTT's native comparison gives the
same Boolean. This lets the kernel check the concrete endpoints without
counting down large naturals during unification. The full proof export
keeps the original terms.

`linked/Runs.antt` compares the four byte predicates in `in_run` with
the extracted predicates for leading blanks, spaces and tabs, encoding
names and line text. For every start through EOF, `scan_run` stops at
the start plus the length of the longest matching prefix of the suffix.
The proof uses the first nonmatching byte when the run ends before EOF.

`linked/Marker.antt` compares `at_coding` with the extracted seven-byte
test. A colon or equals sign at the last position proves that the whole
marker lies in the source, since an out-of-bounds read yields zero.
The `hit` and `miss` lemmas connect a marker, optional spaces and tabs,
and a nonempty name to the specification's answer at that position.

`linked/First.antt` compares `declared_name` with the extracted search
on a single line ending at the first LF or EOF. The proof shifts the
specification's line offsets into the source, skips positions ruled out
by the loop invariant, and returns both bounds of the first matching
name. It also covers missing markers, empty names and lines whose first
nonblank byte is not a comment marker.

`linked/Second.antt` compares `blank_or_comment` and `second_line_name`
with their extracted counterparts. A lone CR counts as a line break
for the blank-line test. Only LF ends the search for a declaration.
The `selected` theorem proves the first line takes precedence and
the second is eligible only after a blank or comment line with an LF.
It preserves both offsets of the selected name or the absence of one.

`linked/EncodingNames.antt` compares `check_declaration` with the
extracted encoding check when the caller supplies the source's actual
BOM flag and corresponding start offset. The proof compares the bytes
of the selected name with the UTF-8 prefix rule and the alias state
after the final byte. Only the prefix rule applies with a BOM. Rejection returns
`UnsupportedEncoding` at the first byte of the name.

`linked/LexerStart.antt` follows `start_state` through the capacity
calculation, BOM test and encoding check. Both error paths preserve
the exact error. On success, the proof compares all eleven fields of
the lexer. With a BOM the cursor starts at byte three and the token
list contains exactly the mark. Otherwise the cursor starts at zero
with no tokens.

`linked/Blanks.antt` compares `scan_blanks` on any byte slice and
starting offset. An induction over the scan budget connects each
native whitespace and line continuation step to `Spec.Lexical.between_tokens`.
A backslash must be followed by a newline and at least one more byte.
Both failure cases report the backslash's offset. The proof recovers
the exact extracted return value from `scan_blanks_eq`.

`linked/Stack.antt` checks the two ways to save a stack entry. Inside
the backing vector, the extracted mutable index returns a function
that writes the new value at the selected slot. Otherwise the vector
grows by one element. `linked/Saves.antt` uses that proof for both
`save_indent` and `save_context`. Under their existing depth limits
of 99 and 149 respectively, all eleven lexer fields agree, including
the contents of slots above the new stack depth.

`linked/Columns.antt` compares `advance` with `Spec.Lexical.next_column`
and the width check that precedes it. A tab rounds one count to the
next multiple of eight and increments the other by one. Form feed
resets both counts unless a column was already too wide. The proof
of `final_column` checks both dimensions after a line continuation,
including the case where the saved column is zero.

`linked/LeadStep.antt` compares `scan_step` at every in-bounds
position. A line continuation moves both offsets to the end of the
newline and saves the column unless a nonzero one is already saved.
The other path advances the offset by one and updates both column
counts. The proof compares every field and the exact error on either path.

`linked/Leading.antt` connects the native `scan_indentation` loop to
`Spec.Lexical.leading_whitespace`. Each iteration keeps a matching
extracted scan and enough steps to reach the end of the source.
The step proof shows that running the specification from that scan
still gives the original answer. On a scan error, a nonblank byte
or EOF, `scan_indentation_eq` gives the corresponding extracted
return. This comparison also covers starting positions beyond EOF.
The loop starts after a run of spaces that `space_prefix` reads four at a
time. `lead_spaces` shows that the specification reaches the same cursor
and columns one space at a time.

`linked/Indent.antt` follows every return from `lex_indent`. At
99 levels it reports `TooManyIndentLevels`. Below that limit the
one-column tab comparison can still give `InconsistentTabs`. Both
errors preserve the entire state. Success saves the old column,
sets the new column and position and emits one `Indent` token with
the requested range. This comparison applies whenever the extracted
operation returns. `linked/Capacity.antt` recovers the capacity bound
for that token from the successful vector operation itself. Exceeding
the model's size limit produces an effect distinct from a return.

`linked/Restore.antt` compares all fields after `restore_indent`
whenever the indentation level fits in the backing array. At level
zero the column resets to zero. At a positive level the proof checks
the subtraction and the vector read, including both tab counts in
the restored column. The backing array itself stays unchanged.

`linked/DedentLoop.antt` follows each iteration of `lex_dedents`.
The proof uses the restored state as the input to the token append.
It then checks that the remaining extracted computation gives exactly
the same result as the original call. A caller can reserve a slot for
EOF by setting the token limit below the modeled `usize` maximum.
The bound accounts for one token per saved column and one extra
reset if the column is still positive at level zero.

`linked/Dedents.antt` checks the exit of `lex_dedents` in two ways.
With a valid stack and the token bound above, it proves that the
extracted operation returns and preserves the remaining budget.
With just a valid stack, it proves agreement for every extracted
return. In that case the proof splits the loop at each token append
to recover the space needed for that iteration.

A mismatch with tabs expanded to eight-column
stops reports `InconsistentDedent`. If those columns agree, a mismatch
with each tab counted once reports `InconsistentTabs`. Both errors use
the requested byte offset. The state comparison includes the emitted
tokens on success and on both error paths.

`linked/LineStart.antt` follows `lex_line_start` from the whitespace
scan through the decision to change indentation. At EOF, a line
ending or a comment, only the byte position changes. Other lines
use the final column to select `lex_indent` or `lex_dedents`.
With the initial stack level in bounds, every extracted return
agrees on both the result and all eleven state fields.
The native indentation contracts also preserve the interpolation
stack and its live depth on every return. This includes each iteration
of a dedent and both errors after the loop.
`linked/LexerTry.antt` checks how the scan's `?` forwards errors
and resumes on success.

`linked/Contexts.antt` compares `top` with the head of the reversed
live prefix of the interpolation stack. A zero level or a level past
the backing array returns no context. The `strings_closed` proof uses
this result to identify the exact opening byte of the innermost
unfinished string, even when the array still holds older entries.

`linked/FieldContext.antt` follows `field_context` through the same
stack lookup. Only a replacement field at the current bracket depth
is active. The proof compares the entire returned context and rules
out a match if the stack has no live top entry.

`linked/ReplaceContext.antt` checks how `with_part` changes the depth,
field count and part while preserving the original string opener.
`replace_top` writes only the live slot. A zero level or a level past
the end of the array leaves the entire lexer unchanged. The error
from `unterminated` points to the opening byte.

`linked/FieldChange.antt` connects `open_field` and `close_field` to
the bracket stack. The fourth nested field fails before a brace is
emitted. Bracket errors propagate with the state returned by the
bracket operation. A successful close restores text at the outermost
level or resumes the surrounding format specification, recording the
depth after the pop.

`linked/FieldClose.antt` checks the dispatch at a closing delimiter.
At field depth, a right brace closes the field and the other two
closers report an unmatched bracket. Inside a nested expression all
three use the ordinary stack, including its mismatch error.

`linked/TextContext.antt` follows the native call to `top` and the
conditional call to `outside_field`. Both implementations select code
for an empty stack or a replacement field. Text, format specifications
and resumed specifications keep the exact context. The proof uses
`linked/Trace.antt` to split any successful extracted computation at
a bind and pass the intermediate value through the native contracts.
This proves agreement whenever the extracted computation returns.
Termination of the extracted tokenizer is a separate obligation.

`linked/LexStep.antt` checks the mode chosen by `lex_step` on
every extracted return. The proof identifies the same context
and the call that produced that return. In code mode `linked/Code.antt`
compares the result and all state fields. In text mode the selected
context determines the `lex_text` call in `linked/LexText.antt`.
The next step uses the returned stack, including any field or format
specification changes.

`linked/Implicit.antt` compares `ends_inside_a_line` with the extracted
implicit terminator test. It returns true exactly when the source has
at least one byte after the optional BOM and its final byte is neither
CR nor LF. The proof covers arbitrary bytes, including malformed text.

`linked/Finish.antt` follows `finish` through an unfinished string,
an unclosed bracket, a failed dedent or a successful EOF. String
errors take priority over bracket errors. When both checks pass,
the proof uses an indentation level that fits its backing array.
Given space for the saved columns plus three tokens, it establishes
that the extracted operation returns. Those three slots cover the
optional newline, a possible level-zero reset and EOF. For a known
return, the proof derives space from each successful write instead.
Both guarantees compare the entire returned list, including earlier
tokens and the zero-width ranges of the final tokens.

`linked/EndMarker.antt` gives a further result for a lexer with
no open brackets or string contexts, both columns at zero, no
token on the current line and an empty filtered stream. A final
nonlogical newline preserves all these properties. When both
columns match the target, the dedent loop takes no steps and
returns success without changing the state. The final EOF is
therefore the only token left after filtering.

`linked/Emission.antt` connects `push` and `emit` to the extracted
lexer when the token count is below the modeled `usize` maximum.
The first proof appends the token with the supplied kind and offsets.
The second uses the state returned by that call, moves the cursor and
sets the flag for a line containing a token. Both proofs compare every
field, including the indentation, bracket and interpolation stacks.

`linked/Comments.antt` identifies the result of `scan_comment` at
every offset with the length of the extracted prefix before CR or LF,
added to the starting offset. The length is zero at and beyond EOF.
The `lex_comment` proof composes the initial increment, the scan and
the token append, then checks the final lexer state. The comment spans
the opening byte through the byte before the line ending or EOF.

`linked/Newlines.antt` proves that `line_end_width` agrees with the
longest newline match at every offset. CRLF takes two bytes, a lone
CR or LF takes one, and any other input gives zero. The `lex_newline`
proof checks the end position, the token append and the reset of both
line flags. Only a line with a token at bracket depth zero produces
`Newline`. All other line endings produce `NonLogicalNewline`.

`linked/Trivia.antt` connects both calls to the native `lex_token`
dispatch. For a hash, CR or LF at the cursor, the proof compares
the indexed byte, selects the corresponding extracted computation
and checks its return against both the native result and the full
updated state. It derives space for the token from the extracted
write.

The native `Checked` clauses also keep the exact token and cursor
changes for the next iteration. A comment ends at EOF or just before
a line break. A newline advances by its full width and resets both
line flags. Each path appends one token and returns success. These
facts follow directly from the native calls even before comparing
their results with a return of the extracted lexer.

`linked/TokenWrite.antt` extends the dispatch proof to every first
byte from 128 through 255. A successful `lex_name` supplies the exact
range for the keyword lookup. The comparison checks the emitted token
and full updated state. A failed name returns the same error with the
entire input state unchanged, even if there is no space for a token.

`linked/AsciiName.antt` checks the other identifier path. An ASCII
letter or underscore can lead directly to a name or require a string
prefix scan first. In the latter case the proof compares the prefix
flags and position, the byte at that position and the quote test.
An accepted prefix followed by a quote goes to `lex_quoted`. The
other paths scan the suffix from the byte after the initial letter.
The separate `Plain` condition for stack preservation excludes a quote
immediately following a run of distinct prefix letters at this cursor.

`linked/Code.antt` follows `lex_code` through the line-start check,
the blank scan and the final bounds test. The proof checks which
state survives each error. On success it clears the line-start flag
before scanning blanks, then stops at EOF or calls `lex_token` at
the scanned byte. The comparison needs the initial indentation stack
to be in bounds. Its separate `Covered` condition for stack preservation
uses the blank scanner's specification after the optional indentation step.

`special_covered` proves that condition at a cursor already on
a hash, CR or LF. If the first byte cannot start a gap, every
iteration of `scan_indentation` preserves the initial scan or
proves that taking the iteration was impossible. At those three
bytes `lex_line_start` therefore returns success with the entire
state unchanged. The blank scanner stops at the same position.

`linked/TokenChoice.antt` links a token test to either of two
continuations. `linked/KeywordRules.antt` uses it for the complete
`pass`, `break` and `continue` statement rules. Each proof starts
from the native `Statements.Keyword` contract and the corresponding
checked equation in `Proofs.Parser.KeywordStep`. It covers a zero
budget, an absent or different token, a successful node append and
the arena limit. On a hit, the range is the matched token's range.
The comparison preserves the complete parser state on every return.

`linked/KeywordStatement.antt` follows the guard and dispatch in
`keyword_statement`. For all eleven choices a failed guard returns
a miss and leaves the parser unchanged. A successful guard for
`pass`, `break`, `continue`, `global`, `nonlocal` or imports calls the
corresponding verified rule. Both `import` and `from` select the import rule.
These cases compare the result and final parser state with the
extracted call, including depth and allocation errors. The three
single-keyword statements also retain their node append contracts.

`linked/ExpressionStart.antt` compares `cannot_start_expression`
on every parser state, token index and depth. The expression shortcut
is disabled at depth 32 or below and at or beyond the end of the token
list. Otherwise the proof identifies the token read by both programs.
`tools/native_guards.py` generates the cases for all 99 kinds.
The 19 possible expression starts keep the ordinary parser path.
The other 80 allow the parser to skip the expression alternatives.

`linked/StatementEntry.antt` follows both paths through `simple_stmt_raw`.
The shortcut goes straight to the eleven keyword alternatives. The
other path tries an assignment, a type alias, an expression statement
and finally the keyword alternatives. Only the exact spelling `type`
enters the alias parser. Each miss passes its state to the next rule
at the original position. A hit or error stops the search.

The proof continues through `memo_dispatch`, `memoized` and
`parse_simple_stmt`. With more than 32 units of depth left after descending,
the rule calls `simple_stmt_raw` directly. Otherwise it reads the memo
table. Only a fresh call needs the conditions of the alternatives it
reaches, including those for assignment targets and expressions. A cache
hit reuses the stored hit or miss. Errors preserve the parser state at
the failure.

`linked/StatementItems.antt` follows the semicolon loop after a first
simple statement, with the same entry condition as `StatementEntry`.
Each advancing hit moves the condition to the new end and parser state.
A miss or a nonadvancing hit stops the loop. The grouped statement
then consumes an optional semicolon and requires a newline. A parser
error skips both steps.

`simple_batch` parses the first simple statement once. A newline after it
returns `Statements::One`. Otherwise `simple_stmts_gathered` continues
from that statement and the parser it returned. `linked/BatchEntry.antt`
compares both outcomes, including errors and misses, and carries the
result through `statement_batch`, `parse_statement` and `parse_simple_stmts`.

`linked/CompoundGuard.antt` checks the opening token tests for
function and class definitions and the `if`, `with`, `for`, `try` and
`while` alternatives. The tests include decorator and `async`
prefixes where applicable. When none of a guard's tokens match,
the native and extracted helpers return a miss without changing
the parser, even at depth zero. The caller spends depth separately.

`linked/Series.antt` sequences rules that return different kinds of
values. After a hit the next rule receives the projected value and
starts at the returned position in the updated parser. A miss or
an error stops the sequence. `linked/Branch.antt` uses this for
the shared `if`, `elif` and `while` header. The named expression
condition applies only after the keyword, and the block condition
only after a successful test followed by a colon.

`linked/ElseBlock.antt` shares the depth check and keyword test for
`parse_else_block` and `parse_finally_block`. A missing keyword leaves
the parser unchanged.
After the keyword, `forced` either returns the exact syntax error or
consumes the colon. Only the latter path needs the block condition.

`linked/HandlerBody.antt` compares `handler_body` for any optional
type and name. The block starts after the colon. The handler node
starts at the original `except` and ends at the returned block end.
Only a successful block allocates its body list. The `except_type`
and `type_clause` proofs require the expression condition after the
keyword and the block condition after a matched expression and colon.

`linked/HandlerStart.antt` uses the two-token prefix in
`linked/Series.antt` for `except_bare` and `except_star_type`.
A colon selects the body with neither type nor name. A star selects
the typed clause. Each rule returns a miss with the original parser
if either of its tokens is absent. The second token justifies the
two-position advance from the original cursor.

`linked/HandlerTypes.antt` compares `expression_ends_at` on all
memo entries and uses it in `types_clause` for both `except_types`
and `except_star_types`. After `parse_expressions` matches and the
next token is a colon, the parser reads the single-expression memo
at the original expression start in the returned state. A matched
entry with the same end suppresses the duplicate body attempt.
Unknown entries, misses and different ends allow it.

`linked/HandlerName.antt` compares `named_clause`, `except_named`
and `except_star_named`. Starting at the expression end, the parser
looks for `as`, a name and a colon. Only a complete suffix reads the
name range and enters the block. The range covers the name alone.
A partial suffix leaves the parser as returned by the expression.

`linked/HandlerChoice.antt` compares `parse_except_block` and
`parse_except_star_block` after the depth check. Each tries a single
type, a named handler and then a list of types. Only the plain rule
can fall back to a bare handler. Each miss passes its returned state
to the next alternative at the original position. A hit or an error
stops the search.

`linked/Decorators.antt` compares `decorator`, `repeat_decorator`
and `parse_decorators`. A line requires an at sign, a named expression
and a newline. Only the expression needs its own input condition.
The loop uses the same invariant as the exception handlers. After
the depth check it starts with an empty list. An unchanged cursor
means no match, otherwise the result carries every expression ID
and the cursor after the last newline.

`linked/GatherLoop.antt` compares `repeat_except_block` and
`repeat_except_star_block` from any initial sequence. The loop
invariant connects each later parser, list and cursor to that
initial call. Only an advancing hit builds a singleton and extends
the list. A miss or a nonadvancing hit returns the current sequence
with the parser returned by the child. Errors propagate. The input
condition applies at each cursor reached by advancing hits.

`linked/TryTail.antt` compares `try_tail` after the handlers. It reads
the optional `else` and `finally` blocks in order. A miss contributes
an empty list and keeps that clause's starting cursor. The second
block uses the parser returned by the first. Either error propagates.

`linked/TryStatement.antt` compares `parse_try_stmt`. A successful
`finally` immediately after the body skips both handler loops.
Otherwise the plain loop runs first. If it does not advance, the
starred loop starts with an empty list at the same body end in the
parser returned by the plain loop. An unchanged starred cursor is
a miss. A selected group reads the optional tail and calls
`finish_try` with the corresponding flag. Each child condition is
needed only on paths reaching that child.

`linked/IfChain.antt` compares `parse_if_stmt`, `parse_elif_stmt` and
the shared `if_chain`. A successful `elif` becomes a one-element list
before `finish_if`. Only a miss tries the optional `else` block.
A separate index bounds the number of recursive `elif` calls covered
by the input condition. The caller can supply any finite index.
It does not consume the nesting index of the surrounding block.

`linked/WithStatement.antt` follows a plain or async header and body
through the two list allocations and the final statement node. Failure
of the items allocation skips the body allocation. Both must succeed
before choosing `With` or `AsyncWith`.

`linked/WithChoice.antt` follows both attempts in `with_clauses`.
A parenthesized head and body take priority. A miss at either step
restarts the plain head at the original position, keeping the parser
state left by the attempt. Only a body miss records a position for
the duplicate block test. Errors return immediately.

`linked/WithRetry.antt` compares `block_was_tried` with equality
between the saved token position and the plain header end. When
they coincide, the retry returns a miss without calling the block
parser. Otherwise the proof requires the block input condition.

`linked/WithParen.antt` compares the parenthesized header. It checks
the closing parenthesis and colon after at most one trailing comma.
Both tokens must be present before the parser advances by two.

`linked/WithItems.antt` follows a first item and the comma-separated
loop. `StatementItems` selects the item condition by separator rule,
so a semicolon still invokes a simple statement. The plain head
requires a colon immediately after the sequence.

`linked/WithItem.antt` compares a context expression and its optional
`as` target. Only a comma, a closing parenthesis or a colon can follow a
successful target. A miss keeps the expression end and the parser left by
the target attempt. The expression and starred target have independent
input conditions.

`linked/ForLoop.antt` follows plain and async `for` statements through the
header, body and optional `else`. It carries the original position, target,
iterator, body and keyword choice into `finish_for`. The tail proof also
serves `if` and `while`. The header and block keep their input conditions.

`linked/FlavorProbe.antt` compares the keyword probes for `for` and `with`.
The direct keyword takes priority over an `async` prefix. A prefix
without the requested keyword is a miss. `after_keyword` advances by
one or two positions under its existing overflow precondition.

`linked/ForHeader.antt` follows the target list and `in` test before
calling the iterable parser. The two list conditions can use different
indices. A match returns the pair of node IDs in source order and the
position just after the colon. The two token tests can each return a
miss with the parser left by the preceding list.

`linked/WhileLoop.antt` keeps the original statement position while
`parse_while_stmt` reads the header and optional `else` block. On a
miss, `finish_while` receives an empty list and the end of the header.
On a hit it receives the returned body and end. Both calls use the
parser left by the `else` attempt. The proof requires the header and
`else` conditions only on the paths that reach them.

`linked/CompoundEntry.antt` compares all seven guarded alternatives
of `parse_compound_stmt`. The first accepts `def`, `@` or `async`.
On a miss the next alternative sees the new parser state at the
original position. A decorated class can therefore reach the class
rule and an asynchronous loop can reach `for` or `with`. A miss
on `while` reaches the final `match` rule with the same depth budget.
The nested block conditions come from `Nesting.lines`.

`linked/Blocks.antt` compares `parse_block` at every depth.
After a newline and indent, the statement loop starts two tokens
past the original position. A successful body must end at a dedent,
which the block consumes. Only a miss can start the simple line
alternative, using the parser left by the indented attempt even
when that attempt failed at the closing dedent. The two paths
use the statement loop and simple line conditions respectively.

`linked/CompoundOrder.antt` follows `parse_compound_stmt` through
these seven guards and the final `match` test. Depth zero always
returns the recursion error. At depth one, seven failed guards
reach `parse_match_stmt` with no depth left. Above one, a failed
soft keyword test after the seven misses returns a miss and the
original parser. The proof covers `KwPass` at every depth.

`linked/BinaryOperator.antt` proves `next_operator` at every token
position for all six binary precedence levels. Each table reduces to
the corresponding extracted sequence of tests. The native branches
establish every hit and miss, including the end of the token slice.

`linked/BinaryStep.antt` proves one iteration of the extracted binary
operator loop. The condition on the tighter operand propagates through
each successful allocation, for every finite number of iterations.
A missing operator keeps the current left operand. A missing right
operand keeps the left operand in the state returned by the attempt.
`linked/BinaryStart.antt` composes that proof with the first operand.
Only an advancing first hit starts the loop.

`tools/native_binary.py` connects the native `binary_right` dispatch
and `binary_more` loop to those proofs. The six contracts cover terms,
sums, shifts, bitwise AND, XOR and the raw OR rule. Each level inherits
the conditions on its tighter operand, down to `parse_factor`. The
five public rules spend depth on entry. The raw OR rule runs inside
the memoized call after depth has already been spent.

`linked/Comparison.antt` proves the operand offset for all ten
comparison operators, including a missing second token in `not in`
and a failed attempt at `is not`. The proof of `compare_pair` checks
depth before either token. Only a recognized prefix needs the
`parse_bitwise_or` condition at the resulting offset. It can reuse
an entry or run the raw binary parser there. A match
pairs the projected operator with the operand node. A miss or error
retains the operand call's final parser state.

The generated `ComparisonCalls` proofs use `linked/Guarded.antt`
to combine the ten comparison rules in order. A later rule only
needs its operand condition in the state produced by an earlier
miss. A hit or error skips the rest. The proof checks the full
sequence against the extracted `compare_op_body`, including the
fallback from `is not` to `is`.

`linked/ComparisonLoop.antt` follows `repeat_compare_pair` from any
initial pair of operator and operand vectors. It checks both appends
and the new end on every advancing hit. A miss or a nonadvancing
hit returns both vectors unchanged with the last parser state.
Only advancing hits require another pair at the next position.

`linked/ComparisonTail.antt` starts the loop with empty vectors.
It uses the extracted stopping theorem to justify the single-pair
shortcut in `compare_tail`. Both the shortcut and the general loop
feed the same `finish_compare` contract with the exact operator and
operand lists and the original start position.

`linked/ComparisonEntry.antt` follows `parse_comparison` through the
depth check and the first bitwise OR. On a hit, the native skip test
decides whether to keep that operand or to parse comparison pairs.
Only the second path requires the pair conditions, starting at the
operand's end in the state returned by the operand.

`linked/BuildNode.antt` compares a child call followed by a single
node allocation. The child starts after the optional prefix, and
the parent range starts at the original position. The generated
proofs cover `awaited`, `starred`, `parse_starred_expression`,
`expression_statement` and `parse_yield_stmt` under the child rules'
current cache or depth conditions. A missing prefix, a failed child
or a child error skips allocation. `await_primary_raw` and
`star_expression_raw` retry their second alternative in the state
returned by a miss. `parse_await_primary` checks depth first.

`linked/Unary.antt` follows unary plus, minus and invert through
`parse_factor`, and logical negation through `parse_inversion`.
The proof index counts available recursive entries. Index zero
requires depth exhaustion. Each successor exposes the token test,
recursive operand and remaining alternatives in order. A successful
operand is wrapped at its original prefix position. If the negation
arm misses, the comparison runs under its operand and pair conditions
in the state left by that attempt. `linked/UnaryPlans.antt` defines
the arithmetic recursion separately so comparisons can use the same
factor and power contracts.

`linked/Power.antt` connects `parse_factor` and `parse_power` in
both directions. The base must meet the `parse_await_primary`
condition. Only a hit followed by `**` needs the recursive factor
condition, at the position after the operator and in the state
returned by the base. A missing exponent returns the left hit
with the state from the right operand attempt. Successful powers
allocate a binary node through the end of the right operand.

For `--select-sign`, `linked/SignChoice.antt` recovers the same ordered
alternatives from one unary call or a direct call to `parse_power`.
At depth zero either call must return the depth error at the original
token. At positive depth, skipped signs miss without changing the state.
If the selected sign misses, the power parser receives the state left
by that attempt. This preserves the same recursive operand conditions.

`linked/Augassign.antt` proves `parse_augassign` against the
operator table from `Proofs.Parser.AugassignStep`. Each native
return supplies the preceding misses and either the matched row or
the end of the table. The proof checks the selected operator and
the position immediately after it, or a miss without consumption.
All fourteen paths leave the parser state unchanged.

`linked/LookaheadRules.antt` checks `parse_func_type_comment` and
`parse_t_lookahead` at every token position and depth. With budget
left, the first returns no match. The second matches a left parenthesis,
left bracket or dot and advances exactly one token on a match.
At zero budget both return `TooDeep` at the extracted start offset.
Every return leaves the entire parser state unchanged.

`linked/OptionalMatch.antt` checks two ways of using a child match.
`followed_by_lookahead` returns whether `parse_t_lookahead` matched.
The lambda parser's `optional_kwds` returns the matched node and end
position, or no node and the original position on a miss. Both proofs
preserve the child's returned parser state and propagate its errors.

`linked/SingleNode.antt` connects `dotted_name_first` and
`match_singleton` to the same token test and checked increment.
On a miss both leave the parser untouched. On a hit the first
builds a name with load context. The second selects the token
and literal kinds for `None`, `True` or `False` and builds a
singleton pattern. Both proofs follow the range calculation
through `finish` and compare the entire returned state.

`linked/Constants.antt` follows the same three tokens through
`constant_singleton` when a pattern needs a constant expression.
The token test supplies the index bound for `add_constant` and
`push_constant`. The proof checks the literal kind and range,
the absent string prefix, the returned node ID and the next token
position. It compares the final arena on both success and failure.
An unmatched token leaves the state unchanged.

`linked/NameActions.antt` follows `add_name` through the token
range and arena push for each expression context. `store_name`
uses store context. `parse_fstring_conversion` requires `!` and
a name, creates the name in load context and advances two tokens.
The proof checks both lookahead failures, exhausted depth, the
exact node ID on success and the state returned on allocation failure.

`linked/Capture.antt` proves that `parse_pattern_capture_target`
excludes the soft keyword `_`, requires a name and rejects a following
dot, left parenthesis or equals sign. On a match, the parser stores
the name and returns the position just after it. The comparison
includes the entire arena on allocation failure. The proof for
`parse_double_star_pattern` also checks the leading `**` and passes
the remaining depth and next position to the same target rule.

`linked/ChildNode.antt` passes the child's node ID and end position
to the next parser action. Its proof tracks the state returned by
the child on every path. `linked/PatternNodes.antt` uses that result
for the child rule in `parse_capture_pattern`, `star_capture` and
`star_wildcard`. A miss keeps that state, and an error propagates
unchanged. Only a hit reaches `finish`. In `*name` the name range
starts one token before the child's end, while the pattern range
includes the star. The `*_` case creates a star pattern without a name.

`linked/Choices.antt` connects ordered alternatives to the extracted
`or_else_g` for any projected result type. A hit or an error returns
the first rule's result and state. A miss runs the next rule at the
original position and depth with the first rule's returned state.
The first application is `star_pattern_raw`, which tries `star_capture`
before `star_wildcard`. The outer `parse_star_pattern` consumes one
unit of depth or reports the depth error before either call.

`linked/RuleValues.antt` covers the eleven `from_*` functions used by
the 199 branches of rule dispatch. Given any child result, the native
conversion propagates the same error or miss as the extracted function.
On a hit it preserves the end position and wraps the value in the
corresponding `RuleValue` constructor, including both components of
pairs and the order of every list. The proof covers conversion of a
result. Each child parser still needs its own agreement proof.

`tools/native_rules.py` links all 199 arms in the sixteen dispatch groups
to the extracted group methods. The proof composes the child's parser
state and result with the conversion actually used in that arm. For 36
arms the child's contract holds without a premise about nested calls.
The other 163 contracts require agreement of the calls one level deeper.
`linked/RuleReady.antt` discharges that premise for each of these rules
at every parser state, position and depth. Its `term_at` lemma, for
example, supplies the agreement of every nested factor.
A dispatch arm that calls the wrong child stops the generator.

`linked/PublicRule.antt` follows all 199 rules through the public
`parse_rule` entry point. For each rule, every source and token slice
gives the same answer as the extracted `parse-rule`. This includes
startup failures, errors from the child, misses and the entire
`RuleMatch` on success. A success uses the returned arena and rule
value, then computes the end byte from the final token position.
This proof makes no assumption that the tokens came from the source.

`linked/ImportAlias.antt` proves that `parse_import_from_as_name`
builds the same alias as the extracted parser. In `x as y`, the name
and alias have separate ranges and the node spans all three tokens.
If either the `as` or the second name is missing, `alias_after`
finishes at the original name and leaves the remaining tokens alone.

`linked/DottedAlias.antt` checks `parse_dotted_as_name` against its
extracted equation. After a successful dotted name, the parser reads
the name's range from the updated arena and passes it to `alias_after`.
`linked/NodeText.antt` proves that this read returns the stored range
for an existing node and the empty range at byte zero for an ID past
the end of the arena, including an ID from a cached match.

`linked/Singletons.antt` proves that pushing one value into a new
vector produces the same one-element list for node IDs, text ranges
and optional dictionary keys. A missing key occupies one slot.
`first_item` puts the first node into a sequence and preserves its
end position.

`linked/Separated.antt` checks `separated_item` against its extracted
recursive equation. A missing separator gives a miss with unchanged
state in all twelve variants. When the separator is present, the
child starts one token later with the original depth budget.
For `CommaImportFromAsName` and `CommaDottedAsName`, the proof follows
the child through a hit, miss or error. The dotted name parser
receives the original source bytes.

`linked/RepeatStep.antt` proves one iteration of a loop collecting
node IDs. Each `Program` supplies the child rule, the entry and the
recursive loop. It must prove that the entry runs the loop and that
the loop unfolds to the given child call followed by the progress
test and append. An error, a miss and a hit that does not
advance all retain the parser state returned by the child. An advancing
hit appends exactly one node and resumes at its end. The native
vector's length limit leaves room for that append.

`linked/Repeat.antt` relates the original call to the remaining
computation at the current parser and sequence. The invariant uses
the exact child result and parser state after each native call.
All twelve variants of `repeat_separated` satisfy the loop equation.
For `CommaImportFromAsName` and `CommaDottedAsName` the loop returns
the same sequence or error and the same parser state as the extracted
function for any initial sequence. Its length can exceed its end
position. The end must still increase on each iteration that continues.
The loop can also use a proof that a child is supported at each
separator in the original token stream. The parser preserves these
tokens on every iteration. For `SemiSimpleStmt`, depth above 33
and a supported keyword after each semicolon suffice. With no
separator, the loop needs no child proof for any of the twelve tags.

`linked/IndexedItems.antt` adds a second invariant for comma-separated
expressions, slices, argument items and type parameters. It follows the child
condition for every item, including cache misses. An advancing item transfers
the condition to the new end in the updated state. The original loop
measure and the proofs for the other separators are unchanged.

`linked/OperandCursor.antt` follows the changing parser state for
operands separated by `and` or `or`, expressions separated by commas and
closed patterns separated by `|`. Each step needs the child condition
only if the separator is present. The next step uses the returned
state and end only after an advancing hit. Star expressions can run
on a fresh memo entry or use a cached one. Ordinary expressions and
closed patterns still require a known entry at positive depth.

`linked/Boolean.antt` follows `and` through negations and `or` through
conjunctions, using the same operand condition for the first item
and each subsequent one. A missing separator keeps the first hit.
A sequence shorter than two keeps it too, with the state from the
loop. Otherwise the proof follows the entire node list into the
boolean expression, including errors from list and node allocation.

`linked/ImportNames.antt` proves `parse_import_from_as_names` and
`parse_dotted_as_names` for arbitrary input. The first item and each
item after a comma use the same child rule. The proof compares the
whole list of node IDs and the final token position. It also covers
depth exhaustion, a missing first name and errors from either the
first name or a later item.

`linked/ImportStatement.antt` verifies `parse_import_name`. After the
`import` token, the parser reads the dotted aliases, stores their node
IDs in the arena and builds a statement spanning the keyword through
the last alias. A miss or error keeps the parser state from the call
that produced it, including a failed attempt to store the list.

`linked/ListToken.antt` proves a single-token test for rules that
return lists of nodes. `linked/ImportStar.antt` uses it for the
wildcard in `from m import *`. The `targets_star` helper creates one
alias with the star's range and no second name, then returns its ID
in a singleton list. A missing star leaves the parser unchanged.
An error from storing the alias keeps that call's parser state.

`linked/ImportTargets.antt` proves that `parse_import_from_targets`
tries a parenthesized list, a plain list and a wildcard in order.
A parenthesized list accepts one trailing comma before the required
closing parenthesis. A plain list followed by a comma gives a miss.
Each alternative starts at the same token position in the parser
state left by the preceding miss. Errors stop the search.

`linked/SkipDots.antt` compares the native loop with Rust's `skip_dots`
for every starting token position and count. A dot adds one level
and an ellipsis adds three. Both advance by one token. The first
other token remains unconsumed. If adding the width would overflow
a 64-bit count, both implementations return `TooLarge`.

`linked/ImportLevel.antt` verifies the conversion of a relative
import's dot count to a level. The native `level_of` preserves every
count through 4,294,967,295 and returns `TooLarge` above that limit.
The `from_finish` lemma combines this result with the final node
write for either a named module or a dots-only import.

`linked/FromImport.antt` proves that `import_from_module` agrees with
Rust from the initial `from` test through the final statement.
The dotted name starts at the token after the relative prefix.
The parser then requires `import` and a target list. A failed
list write preserves the state returned by that write. On success
the module range comes from the updated arena and the statement
ends after the last target or closing parenthesis.

The same proof module checks `import_from_dots`. If the scan
consumes no token, this alternative misses without testing the
next keyword. Otherwise it requires `import` and uses the same
target parser and list write. The resulting statement has no
module name and retains the full relative level.

`linked/Ordered.antt` composes the depth check and ordered choices
in `parse_import_from` and `parse_import_stmt`. Each miss passes
the updated parser and the original token position to the next
alternative. Hits and errors return immediately. The generator
in `tools/native_choices.py` checks the native call order and
arguments. AnTT checks the composition against each extracted
function's defining equation and the native return paths.

`tools/native_wrappers.py` applies the same construction to 31 more
parser functions. It resolves each child in the export, including
same-named helpers in the lambda and parameter grammars. The proof
compares the entire ordered call sequence with the extracted definition.
The native return proof also needs the model contract for each child
that can run. The generator propagates the smallest available depth
bound across alternatives, adding one for the parent's depth check.
An unlinked child gives the parent only the zero-budget case.
`parse_params`, `parse_lambda_params`, `parse_maybe_star_pattern` and
`parse_annotated_rhs` currently cover budgets zero and one. The other
27 cover zero. These bounded contracts add no rules to `RuleCalls.Covered`.

`linked/StatementList.antt` proves that `statement_list` propagates
every error and miss, wraps one ID in a singleton and keeps a batch's
whole vector and end position. Both `parse_statement` and
`parse_simple_stmts` compose the conversion with their batch parser
under the single-`pass` line conditions.

`linked/BatchEntry.antt` proves both batch choices with one rule.
At zero depth each returns the depth error without changing the state.
Otherwise the first child can fail, yield one node or miss. Only a
miss enables the fallback, at the same token in the returned state.
For `simple_batch` the first child reads a single line and the fallback
uses `StatementItems` to gather a vector. For `statement_batch` the
first child still requires `CompoundOrder.Ready`, which excludes
compound hits. Its fallback calls `simple_batch`. Both public list
readers preserve these conditions and the final parser state.

`linked/LambdaParam.antt` checks `parse_lambda_param` through the
depth test and name lookup. A name gives `add_arg` room to advance
one token. The argument keeps that name's range, with neither an
annotation nor a type comment. A miss leaves the parser unchanged.
For `add_annotated_arg`, the name still spans one token. The node
keeps the supplied optional annotation and the caller's separate
end position. Both proofs use `Steps.with_value` to pass the exact
result of each computation to the next call.

`linked/LambdaFollow.antt` proves that `parse_lambda_param_no_default`
consumes a comma and leaves a colon for the enclosing rule. The colon
alternative starts from the parser returned by the comma attempt,
including any nodes allocated before the miss. `parse_lambda_kwds`
consumes `**` as one token and delegates to that rule with one less
unit of depth.

`linked/PlainParams.antt` connects the native `repeat_param_no_default`
loop to the lambda parameter rule. Each iteration starts at the end of
the current sequence and uses the original depth budget. An advancing
hit appends the parameter ID. A miss or a hit without progress leaves
the sequence unchanged. All exits, including errors, keep the parser
state returned by the final parameter attempt. The proof covers any
initial sequence.

`linked/LambdaSlash.antt` starts with an empty list at the current
token and requires the parameter loop to advance. The next token must
be a slash. A comma after it advances the cursor once more. A colon
stays available to the enclosing rule. If the comma alternative misses,
the colon alternative repeats the parameter scan from the original
position with the parser state left by that miss. The proof compares
the list of node IDs, cursor and parser state through public `parse_rule`
and covers depth exhaustion and child errors.

`linked/PrefixEnd.antt` checks the parser's `prefix_end` on arbitrary
source bytes and token ranges. The loop stops at the first byte
outside the range, past the last source byte or on a nonletter. A
range starting past the source or at or beyond its own end returns
the original start without reading a byte. Each advancing step and
the nonletter exit use the verified ASCII letter test.

`linked/PrefixHas.antt` proves the parser's prefix search for any pair
of bytes. Each step reads only within the letter prefix and exits on
the first matching byte. The `string_kind` proof specializes the search
to `b` and `B`. A match selects `Bytes` and a miss selects `Str`.

`linked/UnicodeMarker.antt` compares the optional marker produced by
`unicode_marker` on arbitrary ranges. Only a lowercase `u` at the
start yields a one-byte `Str` literal. The test ignores the end of
the range and returns no marker if the start is past the last byte.

`linked/StringNode.antt` links `parse_string` to the extracted parser.
The rule checks the depth budget before testing the token kind. On a
`String` token it uses the token's range for the literal kind and the
optional marker. The proof compares the entire state after allocation
and propagates an allocation error. On success the cursor advances
by one token and the returned ID names the new constant.

`linked/StringStart.antt` compares `parse_fstring` and
`parse_tstring` on depth exhaustion or absence of the respective
opener. Under the same condition for formatted strings, `string_part`
propagates the error or retries `parse_string` in the returned state.
A successful retry requires a plain `String` token.

`linked/StringPieces.antt` compares the middle and format rules of
f-strings and t-strings. A middle rule tries the field before the
literal token. A format rule checks the literal first. A t-string
format uses the nested replacement rule on a miss.

`linked/PieceRuns.antt` compares the four corresponding loops. At
each cursor reached by an advancing hit, the proof uses the same
nesting index for the next piece. A hit advances the sequence only if its
end is strictly larger. A miss or a nonadvancing hit leaves the sequence
unchanged, and an error propagates the parser state at failure.

`linked/StringItems.antt` compares `node_item` and `nodes_items`.
Each node keeps its ID. A constant also contributes its literal
and Unicode marker. All items start with the empty flag cleared.
The loop appends to the supplied vector in node order and checks
the available capacity before each push.

`linked/LiteralRun.antt` compares `run_end` and `run_end_loop`.
The first item always advances the cursor. A literal also consumes
the consecutive literal items that follow it. The loop can stop at
the slice boundary or just before a nonliteral.

`linked/EmptyItems.antt` compares `all_empty` up to the supplied
end position. A nonempty item stops the scan immediately. A start
at or beyond the end returns true without reading the slice.

`linked/FoldRun.antt` compares `fold_run` on any nonempty interval
within the item slice, with an arbitrary prefix of output IDs. It
keeps a nonliteral or a single nonempty literal, skips an empty run
and compares the merged literal's range, kind and Unicode marker
on the remaining path. The result includes the parser state on
both success and allocation failure.

`linked/FoldItems.antt` lifts this comparison to the whole slice.
Its loop invariant connects the current parser, output prefix and
index to the call with an empty vector. Each step uses the returned
run boundary, stops immediately on error and otherwise continues
with the actual parser and vector returned by `fold_run`.

`linked/FillLists.antt` follows each filler write into the parser
arena, including the write at index `u32::MAX`. It compares the
entire updated parser when the requested count is reached or the
next index fails conversion to a 32-bit word.

`linked/RoomFor.antt` compares the short-circuit capacity test in
`room_for` with the sum of the two lengths. If it overflows, the
proof threads the state through both filler calls up to the first
failure or the explicit `TooLarge` return.

`linked/TemplatePart.antt` selects a stored template list or a
singleton node. It compares both vector lengths at the capacity
check and passes the resulting state to `nodes_items` on success.

`linked/CollectParts.antt` compares `flatten_parts`, `template_items`
and `joined_values` on arbitrary slices. One loop proof tracks the
index, parser state and vector of items or node IDs. `joined_values`
passes the same raw flag to every node. The first error stops the
loop before the index advances and retains the failing call’s state.

`linked/ItemJoin.antt` compares `concatenate_tstrings` from the
slice of parts to the finished `TemplateStr` node. It connects the
collected items to the fold and stores the resulting IDs in the
arena. Each failing call returns its own error and parser state.

`linked/ContinuationWidth.antt` compares the escaped line ending
width at every byte inside a supplied range. A backslash followed
by LF or CR consumes two bytes. A CR followed by LF consumes a
third byte only when it lies inside the same range.

`linked/EmptyText.antt` compares `text_is_empty` on any range,
including one ending beyond the source. Raw mode compares the
endpoints directly. Otherwise the loop consumes each continuation
and stops on the first byte with zero continuation width.

`linked/ContentRange.antt` compares the bounds of the literal
body after the prefix scan. The triple-quote test needs room for
both delimiters and checks the next two bytes against the first.
Out-of-source and too-short spans yield an empty range at the
original end offset.

`linked/PartItems.antt` compares the conversion of a single part into items. It tests the
content of a plain literal for emptiness in its own raw mode. A joined part expands its
node list. Other parts use the node after the space check. Each case propagates the
first allocation error and the parser state at that error.

`linked/StringEdges.antt` connects both delimiter tests to the token equality proofs
for formatted strings and template strings. Each test checks the formatted token first
and tries the template token only on a mismatch.

`linked/Openers.antt` checks when a format field needs the string opener index.
Both parser entry points start with an empty index. Before token 64 the backward
scan is already bounded. At later positions, `prepare_format` builds the index if
the previous 63 tokens contain no string delimiter or the nearest delimiter closes
a string. The parser reuses the index for the rest of the file. Each entry stores
the position just after the innermost opening delimiter, with zero outside strings.
Closing a string restores the previous position.
`linked/FormatRaw.antt` checks the indexed prefix test and the fallback for an empty
index or a position past its end.

`linked/EnclosingRaw.antt` follows the backward token scan from any position. A closing
delimiter increases the nesting depth. An opener at positive depth consumes one level.
Only an opener at depth zero supplies the prefix tested for `r` or `R`. Running out of
tokens or starting past the end returns false.

`linked/EscapeEnd.antt` compares the next byte offset and named-escape flag within a
string piece. A brace after a backslash stays available to the pair scanner. A non-raw
`\N{` starts a named escape only when the opening brace lies inside the supplied range.

`linked/PairScan.antt` compares all three fields of the state after one `pair_step`.
A closing brace ends a named escape before the ordinary brace test runs. A brace
otherwise consumes up to two bytes. Only those two cases update the last boundary.

`linked/StringTrim.antt` follows the pair scan through the last boundary. The parser
shortens a range only if the boundary lies strictly inside it and the suffix is empty
under the enclosing raw mode. An unchanged end produces no replacement literal.
A replacement keeps the original literal kind.

`linked/PieceCount.antt` compares the count of nonempty text pieces. It tests each
new boundary and then the remaining suffix in the same raw mode. `pieces_added`
returns the smaller of two and the mathematical sum, including when adding the
inputs directly would overflow.

`linked/TextPieces.antt` follows the count across a slice of node IDs. For each constant
it reads the literal range and adds the piece count with the same cap. A joined or
other node returns zero immediately, including after a nonzero running total.

`linked/NodeValues.antt` compares one update to a string's value list. Empty constants
leave the list alone. A changed literal contributes its new ID and an unchanged one
keeps its existing ID. Joined nodes contribute their children. Failures retain the
state reached by the space check or literal allocation.

`linked/StringDisplay.antt` compares `parse_fstring`, `tstring_raw` and
`parse_tstring` under the input condition of the middle loop. A closing
token enables the prefix read on the returned parser state. The proof
threads that flag through `joined_values`, stores the values, and advances
past the closing token only after `add_list` succeeds.

`linked/FullFormat.antt` compares both `parse_fstring_full_format_spec`
and `parse_tstring_full_format_spec` after the colon and format loop.
At least two text pieces produce a literal over the node range. The
other path joins the values and folds them before storing the list.
Both paths keep the end of the sequence and use the enclosing raw flag.

`linked/FieldInfo.antt` compares `conversion_at`, `after`, `conversion_code`
and `debug_end`. The parser and checker share `conversion_letter`.
`linked/ConversionLetter.antt` relates its result to a letter and the width
of the original UTF-8 character. The checker requires the entire name to
normalize to `a`, `r` or `s`. The tree stores the ASCII value of that letter.
Without one, only a debug field with no format defaults to `r`. A format
moves the debug boundary past the colon only within the source.

`linked/DebugPair.antt` compares `debug_pair` through the final match.
The literal starts after the opening brace and ends one byte before
the debug boundary, with subtraction stopping at zero. The literal
comes first in the joined list. The outer range keeps both boundaries.

`linked/BuildField.antt` compares `build_field` and `build_interpolation`.
Both read the conversion, advance over the closing brace and allocate
the value node. A debug field continues from the resulting parser state.
The interpolation also preserves the original expression text range.

`linked/Replacement.antt` compares the three replacement field rules
assuming their expression and format inputs. It keeps both optional
results and their end positions. Only a top-level template field reads
the original expression text. A replacement inside its format uses
`build_field`, as in an f-string.

The field proofs use a natural number to count available nesting
levels. At zero, a piece must lack the budget or opening brace
needed to enter a field. At a successor, the proof uses the field
body and supplies the smaller index to its format loop. The index
exists only in the proof. Expression inputs still need a witness
for `parse_annotated_rhs` at each field that reaches it.

`linked/StringDepth.antt` proves that the string parser's own depth
budget suffices for every piece and every nested format loop. The
hypothesis covers annotated expressions at smaller budgets, for
every cursor and parser state. Induction on the nesting index
supplies all four piece loops, including the switch from template
interpolation to a nested format field. `IndexGrowth.lift` uses this
result on nested primary and target paths. No separate limit on
adjacent strings or nested formats is required.

`linked/FirstConstant.antt` compares the literal kind and Unicode
marker selected for concatenation. An empty slice, a joined string
or an unrelated first node gives the string kind without a marker.
A constant supplies both fields from the first node.

`linked/JoinConstants.antt` compares `concatenate_constants`. A single
part keeps its node ID and the original parser state. Every other
length uses the first constant's metadata and the combined source
range. The result includes any allocation failure.

`linked/JoinedParts.antt` compares `any_joined` through the first
joined node or the end of the slice. It compares `concatenate_strings`
on both paths. A joined node selects flattening, folding, list storage
and the final `JoinedStr` allocation. Otherwise the parser combines
constants. Both paths preserve the result and final parser state
of the translated implementation, including on error.

`linked/StringRuns.antt` compares `repeat_string_part` and
`repeat_tstring` under the opening conditions at each advancing
cursor. The former can append any number of ordinary literals.
Each successful read consumes exactly one `String` token. This
reduces the loop condition to a test on the original tokens up to
and including the first token that is not a plain string.
Starting from an empty list, each ID still indexes its constant in
the final arena, including after the last unsuccessful read. The
shape lookup at each of these IDs rules out a joined string.
When no first part is possible, either loop must return the original
sequence on success. A child error preserves the state at failure.

`linked/StringChoice.antt` adds a second proof for each loop.
The input gives a nesting index at each cursor reached after a
successful advance. Adjacent strings can use different indices.
`string_part` tries an f-string first, then a plain literal in the
state returned on a miss. The template loop uses the t-string
proof directly. Both keep the child comparison on errors and on
the final read that does not advance.

`linked/StringFallback.antt` follows `strings_full` through the end
of the plain and formatted string run. An advancing run passes the
collected IDs and both positions to `concatenate_strings`. Otherwise
the template loop starts at the original cursor in the returned
state. Its input condition uses that state, including memo writes.
An unchanged template cursor gives a miss. A changed cursor passes
the IDs and positions to `concatenate_tstrings`. Both loops propagate
errors.

`linked/StringEntry.antt` compares `parse_strings` through descent,
lookup, dispatch and the memo write. A saved result needs no token
condition. An unknown entry accepts an isolated plain string or
the runs above with their respective input proofs. The fast path
checks the next token for both
`String` and `FstringStart`. A following `TstringStart` does not
disable the fast path.

`linked/FloatMark.antt` proves that `has_float_mark` returns the
same Boolean as the extracted byte loop for every source, start and
end. The native invariant equates the computation at the current
index with the computation at the original start. A byte other than
`.`, `e` or `E` advances the index by one. Either the requested end
or the end of the source stops the search, whichever comes first.

`linked/NumericKind.antt` compares `number_kind` on arbitrary byte
ranges, including empty, reversed and out-of-bounds ranges. It checks
the imaginary suffix before the binary, octal and hexadecimal prefixes.
For a remaining span of at least two bytes starting with `0`, only
zeros and underscores give an integer. In `x if 09else y`, CPython
3.14.10 reads `09` as a float. Other spans use `has_float_mark`. The
prefix test keeps the `e` in `0xfe` from counting as an exponent.
The lexer decides which numeric spellings to accept.

`linked/NumberNodes.antt` follows `add_number` from the matched token
through its source range, literal kind and arena allocation. Both
`parse_real_number` and `parse_imaginary_number` require a number
token at this stage. Their extracted definitions agree, so AnTT can
reuse the same proof across the two native rules. This compares the
entire parser state on a miss, a successful append or an error.

`linked/SignedNumbers.antt` compares `parse_signed_number` and
`parse_signed_real_number` at every position and depth. The first
checks the next token directly. The second tries a real number and
retries after a minus only if the first call missed. Both paths
through `negate` build a unary minus around the returned operand ID
and preserve its end position. The new node starts at the minus.
`signed_number_alone` checks the token just after the returned
number. A following plus or minus turns that hit into a miss so the
parser can try a complex number. Both paths keep the child’s state.

`linked/ComplexNumbers.antt` follows both operands through `complex`
and `parse_complex_number`. A successful node contains the signed
real and imaginary node IDs in order, the selected binary operator,
and the range through the imaginary operand. A miss in the addition
alternative starts the subtraction attempt at the original position
with the parser state left by that miss. An error stops the choice.

`linked/LiteralChoice.antt` compares `parse_literal_pattern` and
`parse_literal_expr`. Both try a signed number and a complex number
before strings and the three singletons. A pattern wraps a number
or string in `MatchValue` and builds `MatchSingleton` directly for
`None`, `True` or `False`. The expression keeps the original node.
Only the expression tests the string opener before dispatch.
Both rules inherit the corresponding string parser conditions.

`linked/PatternOr.antt` compares `parse_or_pattern` under a condition
on the first closed pattern and each closed pattern reached after a
vertical bar. The initial comparison covers memo hits and exhausted
depth. When the loop does not advance, the parser keeps the first hit
and the state after the loop. Otherwise it stores the alternatives in
order and finishes a `MatchOr` node.

`linked/PatternAs.antt` follows a successful `or_pattern` through
`as` and the capture target. It builds `MatchAs` from the first
node and the range of the last token consumed by the target.
A miss retries `or_pattern` in the resulting state. The same
pattern comparison supplies the fallback of `maybe_star_pattern`.

`linked/PatternSequence.antt` compares `parse_patterns` with the
open sequence first and the single pattern on a miss. An open
sequence stores its elements and finishes a `MatchSequence` node.
Grouped patterns, positional lists and possibly starred lists use
the same closed-pattern condition at each reached child. Only the
possibly starred list consumes an optional trailing comma.

`linked/PatternPair.antt` compares the two branches of `parse_pair_item`.
Mapping keys try a literal and then an attribute before the colon.
A class keyword requires a name followed by an equals sign. It stores
the name only after the value pattern succeeds. Both branches return
the key and value node IDs with the end of the value.

`linked/PairRun.antt` defines the optional key and value projection,
the colon rule and the loop step for a pair of vectors.
`linked/PatternLoop.antt` uses that step for `repeat_pair_item`.
A strictly advancing hit extends both columns and moves the cursor.
An absent comma, a miss or a nonadvancing hit leaves the sequence
intact. The comparison retains the state after the last child call
and propagates a parser error before either append.

`linked/PatternGather.antt` connects `parse_items_pattern` and
`parse_keyword_patterns` to the same loop. It seeds the two lists
from the first successful pair, keeps the selected rule throughout,
and returns both lists and the final token position.

`linked/PatternMapping.antt` compares `mapping_node` for arbitrary
lists of optional keys and value patterns. It removes absent keys,
stores the remaining keys before the values, and preserves the
optional rest name in `MatchMapping`. Either list allocation can
return an error before the final node is built.

`linked/PatternEnd.antt` compares the mapping alternative with items
and no rest capture. It starts one token past the opening brace,
accepts an optional comma and requires the closing brace before
building the node. Its start position remains the opening brace.

`linked/PatternRest.antt` compares both mapping alternatives with
a `**rest` capture. The parser takes the name from the last token
of the capture, before any trailing comma. The mapping ends after
the closing brace. Only the rest-only form creates empty lists.

`linked/MappingChoice.antt` compares `parse_mapping_pattern`.
Adjacent braces create an empty mapping immediately. Otherwise the
parser tries a rest capture, items followed by a rest capture, and
finally items alone. Only a miss opens the next alternative, in the
state returned by the preceding attempt.

`linked/KeywordRanges.antt` follows the class pattern keyword loop
for arbitrary optional node IDs. The two cursors advance together.
A missing key leaves the vector unchanged. A present key appends the
range read from the current arena, including the zero range for an
out-of-bounds ID.

`linked/PatternClass.antt` compares `class_node`. It stores the
positional patterns before reading keyword ranges, then stores the
identifiers and keyword patterns. Each failure returns with the arena
left by the failing write. Only three successful writes reach `finish`.

`linked/ClassPatterns.antt` follows the class head through empty,
positional, keyword and mixed arguments. The mixed form needs a comma
before the first keyword. All three nonempty forms accept a trailing
comma before `)`. `parse_class_pattern` descends once and retries each
form only when the previous one misses.

`linked/PatternEntry.antt` follows `parse_closed_pattern` through
its depth check, memo lookup, dispatch and save. On a fresh entry,
`closed_pattern_raw` tries literal, capture, wildcard, value, group,
sequence, mapping and class patterns in order. Only a miss can advance
to the next alternative. The input conditions of the attempted child
rules still apply.

The separated loop in `linked/StatementItems.antt` also follows
`|` through a fresh or cached closed pattern. After each advancing
hit the next lookup uses the updated memo table and the hit's end.

The index in `PatternEntry.layer` counts how many fresh closed-pattern
entries the proof may follow. At zero, a closed pattern needs a
cached answer or an exhausted depth budget.
At a successor, a fresh lookup may enter the eight alternatives.
The first operand and each operand after `|` use the same index.
Groups, sequence elements, mapping values and class arguments use
the preceding index. Both bracketed and parenthesized sequences
allow nested patterns, as do mappings with a trailing rest capture
and classes with both positional and keyword patterns. The proof
index does not change the parser's runtime budget.

The pair reader takes a nesting index for its first pattern and
reuses it after every comma. Each loop step retains both columns
and checks the next child in the state returned by the previous one.
This applies to both mapping entries and class keywords.

The comma loops for positional patterns and possibly starred patterns
also retain the index across the first child and all advancing hits.
The open sequence requires a comma after the first child. A miss in
the tail produces a singleton, while an error propagates unchanged.

The case rule uses one pattern index for the open sequence and
the single-pattern retry. It reads a guard at the pattern's end.
A missing guard leaves the colon at that token in the state returned
by the guard parser. Only a successful block can allocate its body
list and finish the case. Each child still requires its own input
condition.

The case loop appends the returned node only when the hit advances.
A miss or a nonadvancing hit returns the accumulated cases with the
parser state left by that attempt. The loop propagates a parser error
without trying another case.

`linked/ForClause.antt` follows both `for` and `async for` in a
comprehension. The target starts one or two tokens after the
original position. A successful target must reach `in` before the
iterable parser runs. The filter loop starts at the iterable's end
and its last position ends the comprehension node. The proof assumes
the selected target input and the disjunction inputs for the
iterable and any filters.

`linked/ForClauses.antt` starts with an empty list and returns a
miss when the loop makes no progress. The loop retains the target
nesting index across all clauses. It shares the proof of advancing
node pushes in `linked/NodeRun.antt` with plain parameters.

`linked/Comprehension.antt` compares generator expressions, list
comprehensions and set comprehensions. Only a generator expression
uses the element parser without the extra descent for a named
expression. Each form checks its closing token before storing the
clause list. It counts that token in the final node's range. The
element and the clauses use the selected expression and target
input conditions.

`linked/Early.antt` follows startup errors through the extracted
`parse` and `parse_checked` functions. For any source and any token
slice that fails the size or end marker test, both native public
functions return the same error as their extracted computations.
This proof covers the error propagation through `?`. It leaves the
recursive grammar and subsequent checks on eligible inputs open.

`linked/Depth.antt` proves that `start_offset` and `descend` agree
with their extracted computations for every parser state, token
position and budget. A positive budget decreases by one. At zero,
`TooDeep` carries the token's start offset, or zero past the end.

`linked/Lookahead.antt` connects `at` to `at_kind_spec` for all 99
token kinds. The generated `Kinds.antt` proves that each numeric tag
identifies its constructor and that projecting a kind preserves its
identity. The same lookup proof shows that `optional` and `forced`
advance by one on a match, with room in the index type. On a miss,
`optional` stays in place and `forced` returns `InvalidSyntax` with
the exact offset. Both cases include positions past the token list.

`linked/SoftWords.antt` connects `same_text` to `same_text_iff`
for arbitrary source bytes, ranges and words. It compares both range
bounds, the width and every byte, including the distinction between
a missing byte and zero. The `at_soft_keyword` proof checks the name
test first and compares the spelling at the indexed token's range
only when that test succeeds.

`linked/MatchStart.antt` checks the five bytes of the soft keyword
`match` against the extracted constant. At depth zero it compares
the recursion error for any token. At positive depth, a token other
than a name or a name with different source text gives a miss with
unchanged state.

`linked/MatchStatement.antt` follows a matching name through the
subject, colon, newline, indent and case loop. The loop must advance
and end on a dedent. The parser stores the case list before adding
one to the dedent position and finishing the statement. A failed
write returns its error and the parser state at that write. This
comparison requires the subject and reached case conditions.

`linked/Wildcard.antt` recovers the byte `95` from the extracted
one-element array and its slice. It follows `parse_wildcard_pattern`
through the depth check, the soft keyword test for `_` and the
lookahead for `=`. A match builds `MatchAs` with neither a pattern
nor a name. The proof compares the result and the entire state,
including on a miss, depth exhaustion and arena overflow.

`linked/Conditions.antt` proves how lookahead results combine under
short-circuit evaluation, negation and budget checks. The generated
proofs in `Guards.antt` use these rules for `followed_by_pattern_stop`,
`ends_statements`, `can_try_primary`, `ends_expression`,
`closing_delimiter` and `can_skip_comparison`. Each proof checks the
Boolean returned by Rattle against the extracted computation.
The same method covers all 15 cases of the two `follows` functions
and `starts_keyword_statement`. A lambda parameter can be followed
by a colon, a function parameter by a closing parenthesis, and
either by a comma. The import arm accepts both `import` and `from`.

`linked/Spans.antt` proves both endpoints of `node_range` for all
parser states and token positions. For a nonempty interval inside
the list, `end_offset` takes the end of the last token, even when
that token is layout. Otherwise `last_solid_end` clamps the index
to the list length and skips trailing layout while the index is
above one. At zero it uses the start offset instead.

`linked/Arena.antt` relates `Tree::push` to the extracted result and
the entire updated tree. The proof uses the 64-bit target to show
there is room to append the node with ID 4,294,967,295. When the old
length no longer fits in a 32-bit ID, the result is `TooLarge` and
every field of the tree stays unchanged.

`linked/Items.antt` and `linked/Copies.antt` prove the shared loop that
copies node IDs, optional node IDs, identifiers and comparison operators.
Each extracted loop satisfies the same equation. The proof follows the
slice read, vector append and index increment for every item. The final
length also has to fit in 32 bits. Starting from a representable length
`n`, overflow leaves the first `2^32 - n` items appended, even when the
last append succeeded and the final length check failed.

`linked/Lists.antt` lifts this result to a whole tree. If the starting
length already exceeds the 32-bit limit, the method returns `TooLarge`
without writing any items. Otherwise only the selected vector changes.
`tools/native_lists.py` checks the four methods against their respective
extracted loops on every return path.
The three parser actions `add_list`, `add_optional_list` and
`add_cmp_operators` pass the result and updated arena back to the
caller, including the prefix copied before an error. They leave the
parser's tokens and memo table unchanged. Identifier lists use the
tree method directly.

`linked/Actions.antt` combines the range and insertion proofs at
the calls made by `add_node`. Its conclusion relates both the
returned ID or error and the entire parser state. The proof of
`finish` follows that result through `?`. A match has the new ID and
the requested end position. An error keeps its original value.

`finish_solid` builds the range directly from `start_offset` and
`last_solid_end`. The latter skips trailing layout tokens for the node
range. The returned hit still carries the original end position. The
proof follows the arena update on both the match and the error path.

The same insertion proof checks `add_with_range` for a caller-supplied
range. `add_literal` uses the range of the literal itself. Its
`Constant` node carries the literal and the optional Unicode marker
separately. The comparison includes both ranges, both literal kinds
when a marker is present, and the parser state on allocation failure.
On success the returned ID indexes the exact inserted node. Both
`parse_string` and the plain branch of `string_part` retain that
lookup in their returned state.

`linked/Steps.antt` proves how `?` carries the updated parser through
success and failure. `linked/FileTail.antt` applies it to the two
`add_list` calls and `finish` at the end of `parse_file`. Given the
call results and an end marker, the combined result agrees with
`Proofs.Parser.ListFile.file_tail` for any body vector.

`linked/ActionPlan.antt` pairs a parser computation with a proof
that a sequence of native calls implements it. Each list operation
passes the new arena and list ID to the next call or returns the error
with the arena at that point. The plans for `finish_if` and `finish_while`
store the body and the alternative before calling `finish_solid`.
AnTT compares each complete plan with the corresponding extracted
function by reduction, including the test ID and statement constructor.

`linked/CompoundActions.antt` checks the extra constructor choice for
`finish_for` and `finish_try`. The loop flavor selects `For` or `AsyncFor`
with the same target, iterator, body and alternative. The star flag
selects `TryStar` or `Try` after allocating the body, handlers, alternative
and final body in that order. Each allocation can stop the sequence.

`linked/SpanActions.antt` follows the two helpers that take their
start and end positions as a pair. `finish_class` stores bases, keywords,
body, decorators and type parameters before computing the solid range.
`finish_compare` stores the operators and comparators in separate
buffers in the arena and uses the ordinary range. Both comparisons preserve the
entire parser state on success and on allocation failure.

`linked/ArgumentValues.antt` compares the parameter records built by
`name_default_pair`, `slash_with_default`, `star_etc` and `empty_parts`.
It also checks both forms of `ClassArguments`. A class declaration
keeps the incoming vectors of bases and keywords. The empty class
pattern calls `empty_pairs` for its two keyword vectors and creates
a separate empty vector for its positional patterns.

`linked/Collect.antt` compares each output vector with the names or
values selected from the input prefix at the current iteration.
`pair_defaults` and `present_nodes` drop missing entries.
`pair_optional_defaults` retains each slot, including `None`.
`pair_names` retains every argument ID. At loop exit the full vector
agrees with the extracted helper's content theorem.

`linked/Extend.antt` proves that `seq_extend` appends the entire
borrowed slice to the owned vector, in order. The native result's
length supplies the size bound for the extracted append. This also
checks `seq_insert_in_front` from the singleton through the append.

`linked/SlashArguments.antt` follows both results of `split_slash`.
Positional-only parameters keep the initial names, then the plain
names and finally the names paired with defaults. The second vector
contains the present defaults in order. With no slash group carrying
defaults, the original vector and an empty vector come back unchanged.

`linked/BuildArguments.antt` follows `make_arguments` through the five
list allocations and the final argument node. Each failed write returns
the error and the parser at that write. Keyword-only defaults keep a
slot for every keyword-only name. The proof of `empty_arguments` uses
the same construction with empty parts and equal start and end.
Both `finish_parameters` functions pass the allocated ID and the
original end position to `matched`, or propagate the allocation
error. Their extracted bodies reduce to the same computation.
They share `Actions.finish_from_id` with ordinary node construction.

`linked/NodeText.antt` uses the same bounds and element proof for a
node's complete range and for its start alone. A missing node
gives the zero range or a start of zero, respectively.

`linked/NodeShape.antt` uses that same arena lookup for `shape_of`
and `template_list`. A constant uses the enclosing node's range and
the literal's kind. Joined strings and template strings expose their
own node lists. Invalid IDs give `Other` and `None` respectively.

`linked/ListItems.antt` proves that `list_items` drops the starting
offset from the arena and takes at most the requested number of IDs.
This covers out-of-range starts and truncated lists. On every loop
iteration the output is the prefix already read from that suffix.

`interpolation_text` reads the end of the opening brace and the start
of the first token after `annotated_rhs`. This keeps spaces, comments
and line continuations inside the text. A debug field stops at the
equals sign. The optional equals sign and conversion cannot move the
cursor backwards. A successful format specifier starts at an in-bounds
colon. Otherwise the closing brace supplies the upper bound.
`linked/NodeText.antt` connects both reads to the extracted token vector.
`parse_tstring_replacement_field_text` identifies this range on the
interpolation node, including the child of a debug pair.

`linked/RepeatName.antt` verifies the name sequence loop shared by
`global` and `nonlocal`. Each comma followed by a name adds the name's
range to the vector and advances the cursor by two tokens. Any other
pair leaves the cursor untouched, including a comma at the end of the
input. The proof compares the full vector, including any initial items,
and the final cursor with the extracted loop.

`linked/GatherNames.antt` follows `gathered_names` from the first name
through the loop and the identifier list insertion. A missing first
name leaves the parser unchanged. A match returns the stored list and
the loop's final cursor. If insertion fails, the proof compares both
the error and the updated arena with the extracted result.

`linked/Declarations.antt` checks `parse_global_stmt` and
`parse_nonlocal_stmt` with the same proof. Each rule spends one unit
of depth before looking for its keyword. A name list starts one token
later. A successful list supplies the statement constructor's field
and end position. The proof follows misses, allocation failures and
the final node write through public `parse_rule`.

`linked/Stopped.antt` follows the first iteration of the recursive
statement loop. On a dedent or end marker with at least 65 units of
budget, `repeat_statement` returns the input sequence and leaves the
entire parser unchanged. The caller `parse_statements` spends one unit
on entry, so the same boundary gives `Ok(None)` from budget 66 onward.

`linked/BatchStep.antt` composes each iteration with the rest of the
loop. It preserves the original sequence prefix, appends one node or the
entire group in order, and keeps the parser returned by a failed,
missing or nonadvancing batch. There is no limit on the number of
lines in the proof.

`parse_statements` uses that loop from an empty vector, reports
a miss if its cursor did not move, and otherwise returns the
whole vector at the final cursor. `linked/BatchFile.antt` follows
both outcomes through the EOF test and both list allocations
before constructing the module.

`linked/Nesting.antt` indexes the compound statement condition.
At zero, `CompoundOrder.Ready` covers the depth limit and missed
guards. At a successor, `CompoundEntry.Input` can accept `if`, `class`,
`with`, `for`, `try` and `while` with every body at the preceding index.
Each sibling gets the same index. The index is a proof parameter independent of
the parser's depth budget. The file and its diagnostic retry can use
different indices. Each still needs the header and simple statement
conditions on the paths that call those parsers.
`CompoundReady.lines_ready` proves them all with one more than the
budget as the index.

`linked/StreamFile.antt` applies the same EOF and allocation proofs
to the wider statement loop. Public `parse` needs the loop condition
at depth 1198 for each initial parser built from the tokens. Only a
file miss requires a second loop at depth 1199, from token zero in the
parser left by the file attempt. This retry determines the diagnostic
offset or propagates a parser error. The comparison covers the entire
returned tree or error. `CompoundReady.total_input` proves both loop
conditions for every source and token stream.

`linked/BatchParse.antt` covers the rest of public `parse`: startup
failure, the root assignment on a match and the diagnostic retry on a
file miss. The retry uses the parser left by `parse_file`, repeats the
statement list at full depth and looks up the byte offset at its final
cursor, or at position zero on a miss. The internal `parse_tracked` also
returns whether the parser created a pattern node. `parse_checked` passes
that flag to `check_parsed`, which skips the complex number check when no
pattern exists. `linked/WholeCheck.antt` compares both paths with the
extracted `check_parsed`. The ported Rust theorems show that the skipped
check would have succeeded.

`Whole.whole_file` connects the public tokenizer, parser and checked
parser on the same bytes and token vector. It needs only the source length
bound and a successful specified tokenization. The raw result satisfies
`FileAgrees` and the checked result satisfies `CheckedAgrees`.
`Whole.empty_stream`, `Whole.two_lines`, `Whole.two_statements` and
`Whole.adjacent` apply it to an empty file, `pass\npass\n`, `pass;pass\n`
and `pass pass\n`.

`linked/Whole.antt` constructs an extracted input slice for every
native call to `tokenize` or `tokenize_batched`. It uses the byte and
length bounds that Rattle supplies at each return. The `Public` contract
therefore needs no caller-supplied slice to compare a text or encoding
failure with `Spec.Lexical.tokens` under the lexical size bound.

On an empty file the tokenizer returns just EOF at byte zero.
`Whole.empty_stream` derives that stream from the lexical specification
and applies the whole-file proof to it.

`Whole.pass_file` applies the same proof to `pass\n`. The extracted parser
reads a slice of the very same vector returned by the extracted tokenizer.
The size bound and the token stream follow from the source bytes alone.

`linked/Agreement.antt` applies the ported
`tokenize_then_parse_checked_correct` theorem to those two extracted
returns. It instantiates the universal token argument with the actual
vector, then uses the parser return equality to recover `CheckedAgrees`
for the very tree projected to the native result. On success this
includes the specification parse for all sufficiently large fuel,
the meaning of the root, consumption through EOF and acceptance by
the specification checks. The proof uses the 64-bit target and requires
twice the byte count plus four to fit in `usize`. The transfer lemma works for
arbitrary extracted returns after successful tokenization, including
parse errors.

`tools/native_deps.py` follows the declarations referenced by those
theorems. Before selecting them it reconstructs each source module
from the draft and compares it with the module in the checked tree.
Only the native build uses the shorter proofs of the 37 Unicode
table certificates described above.

The build rechecks the imported AnTT definitions, compares the executable
tokens with the extraction inputs and checks that all quoted MIR modules
and the optimized benchmark are byte-identical between the linked and
ordinary builds. It saves the axiom list as `implementation.verdict.axioms`.
`Whole.tokenize_correct` covers the tokenizer for general input. The
`whole` contract of `parse` covers every source and token stream.
The `exact` contracts of `check` and `parse_checked` cover every source
and token stream, and for `check` every tree. They fix the returned tree
or the error with its offset. `check_mixed_bytes`, `check_conversions`, `check_escapes`
and `check_int_digits` match their extracted functions on every source
and token stream, including the offset of a refusal.
`linked/CheckLoop.antt` proves the token loop they share.

`check_tokens` first tries a combined scan. `check_stream` remembers
whether it saw an equals sign inside an interpolated string.
`retry_fields` tests the token kind only at positive string depth.
Leaving a string preserves an earlier hit. After the literal checks
succeed, `check_stream` runs `check_fields` if it saw such a sign
or a non-ASCII character can supply a letter of a constant name.
On failure, `check_literals`
runs the four checks in order before `check_fields` to preserve diagnostic
priority even when a field error occurs earlier in the file.

`linked/StreamNeeds.antt` follows the decision to skip a number whose
span fits the decimal digit limit. An open string run or a pending
conversion still needs the next token, even if it is a short number.
`Proofs.CheckStream` relates the string
depth to the field stack for arbitrary token slices. An equals sign
outside a string cannot introduce a debug field. `Proofs.AsciiSource`
rules out constant aliases when `no_alias` succeeds. It checks 256 bytes
at a time. Within a window containing non-ASCII bytes, `no_alias_span`
decodes against the whole source so a character that crosses the boundary
is still checked. `linked/AsciiSource.antt`, `linked/AliasSpan.antt` and
`linked/NoAlias.antt` cover the two scans and the window loop.

`linked/NoEscape.antt` covers the fast scan for backslashes. For an
in-bounds span of at least 32 bytes it checks every byte. A backslash,
a shorter span or invalid bounds send the span through the original
escape decoder. `Proofs.CheckEscapeScan` proves that every span the
decoder skips is free of escape errors.

After finding the closing brace of a nonempty `\N{...}` escape, the
decoder checks the name against the single-character names and aliases
of Unicode 16.0.0. ASCII case is ignored. Spacing and hyphens must match.
`linked/UnicodeMove.antt` connects the packed transition table to the
extracted lookup. `linked/UnicodeName.antt` follows the state through
the name, including an early return on an unknown transition.
`linked/EscapeStep.antt` uses that answer when deciding whether to
advance past the brace or report the original backslash.

`linked/ConstantWord.antt` follows each decoded letter of an identifier
that could normalize to `None`, `True` or `False`. The lexer preserves
the raw name. The check rejects aliases of those three constants and
allows other normalized keywords. A test compares the character tables
with NFKC on all identifier continuations in CPython 3.14.10.

`linked/FieldLoop.antt` tracks the brace depth at entry to each f-string
or t-string. CPython 3.14.10 raises `ValueError` on a debug expression
inside two format specifications, as in `f"{x:{y:{z=}}}"`. The next
significant token after the equals sign distinguishes a debug expression
from a keyword argument. A string nested in an expression has its own
starting depth. The check keeps the current depth in the loop state and
saves earlier depths in a vector only when entering a nested string.
`needs_field` skips ordinary tokens while no equals sign is pending.
For names, only a non-ASCII byte or an initial `N`, `T` or `F` can start
a constant alias. Lean proves that each skipped token leaves the state
unchanged. The comparison with CPython is a fixture test. The proof
compares the two implementations with the shared specification.

`check_future_imports` matches on every source and tree, including
trees with list items or a root outside the arena. `specs/TreeViews.antt`
states what each tree lookup reads, and `linked/TreeReads.antt` proves
that the extracted lookups read the same. `linked/FutureName.antt` follows
the normalized bytes for a non-ASCII span, including two-letter expansions.
`linked/FutureWords.antt` compares the module and imported names on both
the ASCII and normalized paths. `linked/FutureScan.antt`
follows the statements after the docstring up to the first one that is
no future import.

`check_complex_parts` matches on every source and tree, including cyclic
trees, unreachable patterns and a root outside the arena.
`linked/ComplexValue.antt` covers the value and key checks.
`linked/VisitOps.antt` gives the marks and the verdict of one visit, for
every kind of node. `linked/MarkScan.antt` follows the descending scan and
its repetition until the number of marks stops changing, and
`linked/ComplexParts.antt` composes them. `linked/WholeCheck.antt` joins
the token, future import and complex literal checks in order, then joins
the parser's `whole` contract with that result.

`linked/WholeCorrect.antt` carries these results to the ported theorems.
Take any source whose doubled length plus four fits in `usize`. If the
extracted tokenizer succeeds on it, then for that token vector the native
`parse` returns a value satisfying the port of `parse_file_correct` and
the native `parse_checked` one satisfying `tokenize_then_parse_checked_correct`.
Those statements keep their own gaps: `TooDeep` at half the depth budget,
`TooLarge` and the offset of `InvalidSyntax`.

## Comparing the two Rattle builds

On the Linux host with the bootstrapped compiler, run
`python3.14 tools/port_runtime.py .tools/implementation/implementation --compare`.
For a standalone extraction pass `.tools/rattle-model` instead. Use
`--rattle PATH` for another checkout of the compiler.

The control build reads the exact files recorded by Charon. It restores
only the target and dialect directives, adds a bounds proof for the ASCII
loop and uses Rattle's default tactic. The other build uses the original
library with its contracts. Both use the same paths for the example drivers
because panic messages include those paths.

For `bench`, `tokens` and `tree`, this compares all quoted MIR modules
in the two verdicts, including dependencies, and the O3 executables.
Each executable must match its checked verdict without extra assumptions.
This tests whether removing contracts changes the program Rattle checked.

## Comparing theorem statements

The Rust checker has a private copy of the parser's text comparison.
Rattle shares the parser function. `TextEq.lean` proves that both Rust
functions and their loops are equal. `Transport.lean` derives the checker
postcondition for the shared function. Check these lemmas, then compare
the two full exports from this revision.

```sh
python3.14 tools/port_proofs.py dump .tools/shared --module TextEq --module Transport
python3.14 tools/port_proofs.py check .tools/shared .tools/shared-result
python3.14 tools/compare_lean.py .tools/all-proofs .tools/implementation
python3.14 tools/compare_proofs.py .tools/all-result/out/draft .tools/implementation-result/out/draft
```

The comparison requires proof terms in the expected modules for every
theorem declaration and example in `Proofs` and `Spec`.
This includes private theorems. Three names occur in two modules each.
To preserve both proofs, the exporter marks one declaration in each
pair private in the temporary Lean sources. It checks that both proof
terms reach AnTT and that the two declarations have the same type.

The full target also checks every Rattle proof against the Rust AnTT
statement. To run that step separately, add `--against .tools/all-result`
to the implementation `check` command, after checking the Rust reference.
The driver generates `Parity.jsonl` in the implementation draft. Each
declaration takes its type from the Rust translation and its proof from
the Rattle translation. It resolves the generated function imports using
their Lean names and the helper and bound mappings below. Both kernels
check the declarations with the rest of the implementation. This permits
different binder names and let bindings without relaxing the type check.

For a full export, the driver publishes `complete.json` only after both
kernels finish successfully. It records hashes of the manifest, drafts,
project, checked sources and final statements, plus the reference record
for `--against`.
Witness generation and native linking recheck these hashes and both
diagnostic files. Rerun `check` in a fresh directory for older results
or if a run was interrupted before publication.

After all native package transformations, `check_public_contracts`
checks each required public postcondition against a separate inventory.
It requires the named function, totality, the exact predicate and its
arguments, and the import that resolves the predicate. The executable
source comparison alone cannot detect an omitted postcondition.

The first comparison reads the theorem types in the pinned translator's
`LNDUMP1` format. It compares elaborated expressions structurally, using
bound variable indices and fully qualified constant names. The two
exports may use different local binder names and share subterms differently.
It maps the 14 helper names listed in `tools/compare_lean.py` to their new
locations. Lean also assigns a different name to the proof that 256 fits
in a machine word in `continuation_table`. The comparison checks that both
constants are theorems with identical types before accepting that change.

The comparison also checks the required statements and their imports,
including `parse_tstring_replacement_field_text`.
It ignores the partition number of generated function modules and changes
one call in `seedbed_python.checkpass.text_is_eq` according to the equality
above. It can detect drift in the exported statements. It does not compare
the bodies of all imported definitions. Run both full kernel checks
separately to validate the proof terms.

## Checking the Lean reference in AnTT

`tools/port_proofs.py` exports elaborated Lean terms after `make verify`.
The second step generates AnTT source and checks it with both standalone
kernels. It can run on a different host with the same Seedbed checkout,
a copy of the dump directory, the same Rattle revision as above, Python
3.14 and Cargo. The dump records the hashes of the Rust library, grammar,
Lean sources, proof adapters and export tools. Checking rejects missing,
changed or added inputs. Regenerate older dumps without this inventory.
Use fresh directories for each dump and result. Run these commands from
the repository root.

```sh
(cd .tools/rattle/antt && cargo build --locked --release -p antt -p antt-core)
python3.14 tools/port_proofs.py dump .tools/token-proofs \
    --theorem seedbed_python.checkpass.check_tokens_correct
python3.14 tools/port_proofs.py check .tools/token-proofs .tools/token-result
```

Omit the selectors to export all of `Proofs` and `Spec`. The driver rebuilds
both libraries with the specialized grammar in the dump directory. Set
`JOBS` to limit parallel Lean processes. The default is two. The export
requires every theorem in `theorems.txt`, the specification of every
reachable parser rule and `tokenize_then_parse_checked_correct`.
The checker looks for these theorems again in the generated AnTT terms.
Both full exports also give the anonymous Lean examples names in the
temporary sources. The checker requires a proof term for every example
in the inventory. For lexical examples involving UTF-8 literals, Lean rewrites
the round trip through a string with `String.toList_ofList` before
evaluating the original proposition. The column limit example uses
definitional equality to avoid deciding equality on two large numbers.
Run the examples separately with
`dump .tools/example-proofs --examples` and
`check .tools/example-proofs .tools/example-result`.

To limit memory use, the driver splits the large `SeedbedPython.Funs` module
at declaration boundaries and updates its importers. Each signature and
proof term stays intact. The original drafts remain in `out/unsplit`.
The checker uses 24 MB batches for specialized proofs unless `BATCH_MB`
is set. Use `JOBS=1` on machines with limited memory.

```sh
python3.14 tools/port_proofs.py dump .tools/all-proofs
python3.14 tools/port_proofs.py check .tools/all-proofs .tools/all-result
```

Repeat `--theorem` for several statements, or use repeated `--module` options
such as `--module Proofs.Cursor --module Proofs.Lexical.LineBlanks`. Add
`--specialize` when the selected terms use the nested types of the parser.
Supply `--rattle PATH` before the command for another checkout.
A missing requested proof fails the check.
See `out/fail.tsv` for translation failures and `left-out.tsv` for exclusions
during checking. The generated library is in `tree/src`. A successful named
run writes the checked statements and their assumptions to `statements`.

Use `dump .tools/lexer-proofs --lexical` followed by
`check .tools/lexer-proofs .tools/lexer-result` to check the tokenizer,
its lexical specification and the named lexical theorems. This includes
`Proofs.Lexical.Lines.tokenize_correct`, which relates the Rust tokenizer's
result, including errors, to `Spec.Lexical.tokens` for inputs satisfying
`2 * source.length + 2 ≤ Usize.max`. For dumps that depend on the identifier
tables, `reference/Xid.lean` proves the original bounds, pairwise ordering
and containment statements. It checks each range against the previous
upper bound and proves by induction that every pair is ordered. It also
proves that each identifier start range lies inside a continuation range.

Use `dump .tools/ascii-proofs --module NativeAscii` followed by
`check .tools/ascii-proofs .tools/ascii-result` for the statements used to
compare Rattle's byte operations with Rust. This module is exported alone
to keep the generated names stable. It relates the four ASCII predicates
to their Rust results for every byte. For byte lookup it uses the byte
values of the Rust slice and index and proves the result is zero past the end.

## Checking the Rattle implementation against Rust

Use `--native` to include the linked lexer proofs. Use fresh directories
and run the second step on Linux.

```sh
python3.14 tools/port_proofs.py dump .tools/native-proofs --native
python3.14 tools/port_proofs.py check .tools/native-proofs .tools/native-linked --link
```

This checks both AnTT kernels, then builds a temporary Bazel package
from the Rattle sources. It adds a second postcondition to `byte_at`,
`is_line_end`, `is_digit`, `is_name_start` and `is_name_continue`.
Each total function must prove that its return value agrees with the
corresponding operation in the exported Rust model. For lookup this holds
for every Rust slice and index whose values match the Rattle arguments.
The Rattle proofs in `reference/NativeAscii.antt` relate the two
representations of booleans, byte lists and indices.

`reference/NativeLines.antt` adds `is_blank`, `starts_gap`,
`line_end_width` and `scan_comment`. The width proof covers both early
returns and the zero case. For any start position, the comment proof
relates the first line ending or end of input to the length of the
prefix consumed by the Rust scanner. To check just the first five
functions, use `--module NativeAscii` in place of `--native`.

`NativeBlanks` checks `continuation_end`, `skip_blank` and `scan_blanks`.
The first two require an offset inside the source. The scan covers
both successful stops and errors at line continuations.

`NativeUtf8` checks the byte order mark, continuation bytes, payload
and second-byte bounds. It also checks `decode_two`, `decode_three`,
`decode_four` and `decode`, including early returns for malformed input.

`NativeText` checks `check_text` over the entire input, including
the position of the first invalid byte or NUL.

`NativeBlock` checks `ascii_block` for starting positions up to and
including the end of the source. The Rust helper subtracts the starting
position from the source length. The ordinary Rattle contract also
covers starting positions beyond the end.

`NativeEntry` links the public `tokenize` function on inputs that fail
the NUL-free UTF-8 check. For any Rust slice representing the same bytes,
the Rust tokenizer must return the same first error and byte offset.
The Rattle contract establishes termination and panic freedom on all
inputs. This link makes no claim about token equality on valid text.

The linked verdict allows excluded middle, choice and `ml.Base.Choice.eps`.
The driver checks this list in `bench.verdict.axioms` and saves the file in
the result directory. It also compares the linked O3 benchmark executable
byte for byte with the ordinary build. The ordinary build keeps its original
assumptions. The additional postconditions cover these 23 functions only.

## Checking the specialized grammar

The separate `--grammar` run exports `Spec.Peg`, `Spec.PegLemmas`,
`Spec.Grammar`, `Spec.Phase1`, `Spec.Actions`, `Spec.Checks`,
`Proofs.Grammar` and selected modules from `Proofs.Parser`.
Run `dump .tools/grammar-proofs --grammar` and then
`check .tools/grammar-proofs .tools/grammar-result` with the same driver.
It replaces recursive uses of `List` and `Option` in the three data types
with mutually recursive types in the dump directory. Lean checks
`grammar/Iso.lean` against the originals and proves both round trips for
the grammar expressions, parse trees, ASTs and their containers. AnTT
checks the specialized definitions and lemmas.

The parser proofs cover grammar progress, fuel sufficiency, memoization,
the interpretation of arena nodes, assignment boundaries, tokens that
cannot start expressions and agreement of the Rust model's `parse_pass_stmt`
with the specialized grammar. The expression proofs include conditional
expressions, atoms, lookahead and comma-separated lists. Step theorems
assume specifications for the subrules they call. The module list is in
`tools/port_grammar.py`.

Lean also checks that changing the recursive types preserves parsing.
`Iso.exec_eq` covers expressions and `Iso.parseRule_eq` covers calls,
including left recursion. `Iso.spine_eq` checks the tree actions for all
199 rules. `Iso.parse_file_eq` relates the two specifications for every
source, token stream and recursion budget. It preserves successful trees
and stop positions, failed matches, errors and exhausted budgets.
`Iso.parse_file_iff` proves agreement in both directions. `Iso.check_eq`
and `Iso.check_decode` preserve the result of the seven post-parse checks
on any tree in either representation, including the exact error.
`Iso.checked_file_eq` combines these results for a parsed file and
its significant tokens.

The comparison uses the original nested types in Lean. AnTT checks the
specialized side. The full export also includes the proofs that relate
the Rust implementation to the specialized specification.

The translator inserts explicit casts for Aeneas's signed integer bounds.
`reference/Memo.lean` supplies case proofs for two generated equations at
the 32-bit memo sentinels. Both proofs use the original statements.
This translation uses upstream's classical assumptions, including excluded
middle and choice. It proves properties of the Aeneas model of the Rust
code. Only the temporary linked package imports the translated library.
