# PHP 8.5.3 coverage

[Roadmap](2026-12-29-php-rust-lean.md) · [Lean specification](../lean/Spec/PHP)

| Area | Specified | Rust | Proved | Tested |
| --- | --- | --- | --- | --- |
| Byte access | Optional byte at a zero-based offset | `read_byte` | [Exact result for every slice and offset](../lean/Proofs/PHP/Source.lean) | All 256 bytes, empty input, EOF and maximum offset |
| Closing tags | `?>` followed by at most one CRLF, CR or LF | `closing_width` | [Exact lookahead, newline width, tag width and progress](../lean/Proofs/PHP/Boundaries.lean) | All two-byte inputs and all two-byte suffixes, truncated input and maximum offset |
| Opening tags | Long and echo openings, short tags off | `opening` | [Exact kind, width, separator and progress](../lean/Proofs/PHP/Opening.lean) | All eight capitalizations, all separator bytes, truncations, echo and short tags |
| HTML | Longest prefix without an opening | `html_end` | [Termination, exact span, uniqueness and progress](../lean/Proofs/PHP/Html.lean) | All two-byte prefixes before an echo tag and a truncated long tag, offsets and near misses |
| Script whitespace | Space, tab, CR and LF | `whitespace_end` | [Exact longest run, termination and progress](../lean/Proofs/PHP/Whitespace.lean) | All two-byte prefixes, vertical tab, form feed, EOF and maximum offset |
| Initial echo keyword | ASCII spelling and fragment boundary | `initial::echo_keyword` | [Exact result and four-byte span](../lean/Proofs/PHP/Echo.lean) | All capitalizations, single-byte substitutions and two-byte suffixes |
| Initial scan outside PHP | HTML, either opening tag or EOF | `initial::next_outside` | [Exact kind and span, progress and EOF equivalence](../lean/Proofs/PHP/Outside.lean) | Mixed HTML, binary prefix, EOF and maximum offset |
| Initial scan inside PHP | Closing tags, whitespace, echo, single digits, plus, star, semicolon, EOF | `initial::next_inside` | [Exact result including unsupported input](../lean/Proofs/PHP/Inside.lean) and [width bounds](../lean/Spec/PHP/Inside.lean) | All two-byte inputs, mixed script, EOF and maximum offset |
| Initial file scan | Repeated reads and mode changes | `initial::scan` | [Termination and exact stream or failure on every slice](../lean/Proofs/PHP/Scan.lean) | 73,995 PHP raw streams and 73,991 parsed streams |
| Initial grammar | [HTML, empty and echo statements, left associative sums and products](../lean/Spec/PHP/Parse.lean) | `initial::parser` | [Soundness, completeness, uniqueness and exclusion on error](../lean/Spec/PHP/Derivation.lean) | Two mixed trees, 16 operator trees, missing operand, missing terminator, unsupported literal |
| Initial tree storage | [Flat rows with byte offsets](../lean/Spec/PHP/Postorder.lean) | `initial::parser::Row` | Exact decoding in both directions, injectivity and row count bound | Mixed tree, missing operands and incomplete echo |
| Initial parser transitions | [Phase and pending operator offsets](../lean/Spec/PHP/Transition.lean) | `initial::parser::transition` | [Exact mode, rows and errors](../lean/Proofs/PHP/Transition.lean), equivalence to each tree step and row count bound | Multiplication inside addition, repeated addition, semicolon, malformed spans and missing operands |
| Initial token parser | Terminal projection and `Initial.run` | `initial::parser::parse_tokens` | [Exact encoded tree or diagnostic on every token slice, vector bounds and termination](../lean/Proofs/PHP/Driver.lean) | Both mixed files, closing tag as semicolon, EOF after trivia |
| Initial file parser | [Byte length at EOF and encoded derivations](../lean/Spec/PHP/File.lean) | `initial::parser::parse` | [Exact result for all bytes, decoded tree iff derivable, exclusion on error and both mixed trees](../lean/Proofs/PHP/File.lean) | 73,989 Bison trees, four shared errors, two unary plus differences and a long chain |
| Full context-free grammar | [Ordered tree derivations](../lean/Spec/PHP/Full/Grammar.lean) and [all 635 productions](../lean/Spec/PHP/Full/Rules.lean) | Open | Forest arity and [a projected echo file](../lean/Spec/PHP/Full/Examples.lean) | Rule bodies, external token numbers, precedence and conflict decisions |
| Full tree encoding | [Shifts and reductions in postorder](../lean/Spec/PHP/Full/Replay.lean) | Open | Exact decoding both ways, unique symbol and terminal yield per tree | Echo file, empty rule, missing and reversed children, extra roots, wrong symbols and unknown rule |
| Full terminal projection | [External token numbers to parser symbols](../lean/Spec/PHP/Full/Projection.lean) | `project_kind` | [Exact result for every 16-bit ID](../lean/Proofs/PHP/Projection.lean), skips, EOF, symbol bound and retained leaf spans | All 65,536 IDs and PHP's 152 named tokens |
| Initial trees in the full grammar | [Expansion into productions](../lean/Spec/PHP/Full/Embedding.lean) | Existing initial parser | [Every successful translated parse gives a full grammar derivation](../lean/Proofs/PHP/Embedding.lean) | Echo tag expansion matches the explicit full tree |
| Comments | [Line and block boundaries, documentation, unfinished blocks, property context](../lean/Spec/PHP/Full/Comments.lean) | `read_comment` | [Exact result for every slice, offset and context flag](../lean/Proofs/PHP/Comments.lean), termination, first marker, uniqueness, progress, bounds and exact condition for an unfinished block | 196,628 raw and 195,348 parse probes |
| Labels and variables | [First byte, continuation and dollar prefix](../lean/Spec/PHP/Full/Labels.lean) | `label_end`, `variable_end` | [Exact longest label, misses, variable spans, termination and progress](../lean/Proofs/PHP/Labels.lean) | All two-byte sequences after a property operator and a dollar, EOF and maximum offset |
| Name shapes | [Plain, qualified, relative, absolute and separator](../lean/Spec/PHP/Full/Names.lean) | `read_name` | [Exact result for every slice and offset](../lean/Proofs/PHP/Names.lean), termination, equivalence with maximal segments, misses and progress | 512 namespace capitalizations in three contexts, incomplete segments and a chain of 100,000 labels |
| Keyword candidates | [ASCII case folding and 80 single-label spellings](../lean/Spec/PHP/Full/Keywords.lean) | `keyword_candidate` | [Exact result for every byte slice](../lean/Proofs/PHP/Keyword.lean), inventory, spelling uniqueness, misses, label and width bounds | All 19,804 capitalizations and 320 near misses in both PHP modes |
| Packed keyword lookup | [Base 256 encoding with a length marker](../lean/Spec/PHP/Full/KeywordKey.lean) | `keyword::pack`, `keyword::lookup` | Injectivity on bytes, 128-bit bound through 15 bytes, exact table, binary search and termination | Every byte fold, every entry and gap, empty input, zero bytes and the longest spelling |
| Setter visibility | [Adjacent case-insensitive `(set)` suffix](../lean/Spec/PHP/Full/Visibility.lean) | `after_visibility` | [Exact prefix comparison, termination, kind and end at every offset](../lean/Proofs/PHP/Visibility.lean) | All 5,632 capitalizations and every single-byte replacement in the suffix |
| Lookahead trivia | [Sequences of whitespace and terminated comments](../lean/Spec/PHP/Full/Gap.lean) | `lookahead::advance` | Positive piece length, exact transitions, recognition in both directions and exclusion after all states fail | 260,116 raw ampersand probes and 196,208 successful parse comparisons |
| Contextual lookahead | [Suffixes of `yield`, `enum` and single ampersands](../lean/Spec/PHP/Full/Lookahead.lean) | `after_yield`, `after_enum`, `after_ampersand` | Rightmost qualifying start, misses, early exit, termination, token end bounds and [unique longest match](../lean/Spec/PHP/Full/Longest.lean) | 4,704 raw and 1,121 successful parse probes |
| Words and property names | [Maximal name or first property label](../lean/Spec/PHP/Full/Words.lean) | `read_word` | [Kind, end, misses and progress for both modes at every offset](../lean/Proofs/PHP/ReadWord.lean) | Contextual endings, qualified keywords, incomplete segments and all keyword capitalizations after both property operators |
| Script punctuation | [Fixed spellings and single ampersand resolution](../lean/Spec/PHP/Full/Punctuation.lean) | [Reader](../crates/seedbed_php/src/punctuation.rs) | [Table contents, longest spelling, misses and progress](../lean/Proofs/PHP/Punctuation.lean) | 8,793 punctuation probes, 450 competitors and 63 parsed fixture spans |
| Spaces and tabs | Longest run excluding line breaks | `blanks_end` | [Exact end at every offset, termination, longest prefix and bound](../lean/Proofs/PHP/Whitespace.lean) | All 65,536 pairs, EOF and maximum offset |
| Script casts | [13 spellings, token kind, end and diagnostic category](../lean/Spec/PHP/Full/Casts.lean) | `read_cast` | [Exact table and result at every offset](../lean/Proofs/PHP/Casts.lean), match in both directions, misses, minimum width and end bound | 7,984 PHP probes and four void cast contexts |
| Numeric offsets | [Digit runs and separators](../lean/Spec/PHP/Full/Digits.lean), [decimal and prefixed runs](../lean/Spec/PHP/Full/Whole.lean) | Open | Longest prefix in both directions, misses, progress and byte bounds | 67,869 raw offset probes |
| Full scanner, disambiguation, parser and checks | Open | Open | Open | Open |

The [Zend inventory](../crates/seedbed_php/grammar/README.md) records all 635
productions including artificial acceptance, 49 empty rules, 185 terminal slots
and 189 nonterminals. Four rules override precedence. `make php-generate`
renders the independent Lean grammar from the two pinned inventories without
reading any automaton. `make php-grammar` checks the result against the index.

`Full.Derives` relates a symbol, a tree and its exact terminal sequence. Each
branch must name a production and its children must derive the right-hand
symbols in order. `Full.echo_file` derives the projected tokens of `<?=1?>`
from the augmented start. The relation admits ambiguity. It places no lexical
constraints on offsets and runs no reduction actions.

The Lean decoder takes an explicit trace. Each shift records the whole terminal.
A reduction pops exactly the ordered right-hand symbols of its production.
`Full.decode_iff` proves that replay ends with a single tree and symbol exactly
when the tree derives the shifts and the trace is its postorder encoding.
`Full.derives_iff` gives the converse starting from a proposed tree and input.
Each tree determines its symbol and terminal sequence. An input may still have
several trees. The decoder does not choose which action to take next.

`Full.projectKind` skips exactly comments, documentation comments, opening
tags without echo and whitespace. It projects an echo tag to echo and a
closing tag to a semicolon. Only token zero gives EOF. The invalid slot
receives unassigned numbers, including a literal ampersand. Both classified
ampersands have their own symbols. The projection preserves both endpoints
even on a zero-width terminal. It does not interpret lexical errors or
decide which tokens actually reach the parser.

Rust uses a generated 413-byte table with 255 for trivia. The Lean kernel
checks the decoded translation of every entry against `Full.projectKind`.
The proof covers the array access and the fallback for all larger IDs.
The Rust test uses the external numbers in the pinned inventory.

On Spark, `php-aebc56-projoracle` checked `token_name` and the PHP 8.5.3
constants for IDs 260 through 411. PHP names the scope operator
`T_DOUBLE_COLON` where the grammar uses `T_PAAMAYIM_NEKUDOTAYIM`.
Both modes agreed on tags, comments and the two classified ampersands.
Raw tokenization returned a literal ampersand in `"$x[&]"`, a zero-width
string content token in `"$x[ bad]"`, a bad character for NUL in script
and a comment for an unfinished block. Parse mode rejected all four.

`make php-comments PHP_CLI=/path/to/php` compares Lean with 64-bit PHP
8.5.3 using short tags off. Spark job `php-aebc56-cm01` checked all two-byte
suffixes after `/*`, `//` and `#`, plus 20 cases including NUL, documentation
whitespace, closing tags and both property operators. The first token at
the probe must agree on comment kind and exclusive end or on absence.
PHP recognizes `#[` as a line comment while waiting for a property and as
an attribute opener in ordinary script. The caller supplies that context.
Spark job `php-aebc56-croracle` also ran those probes directly against
Rust, reconstructing each input including its PHP opening and optional
property access. Rust agreed on presence, kind, end and unfinished flag.
The reader leaves line endings and closing tags after line comments for
the next token. It includes a block's closing delimiter in the span.

Parse mode required identical token arrays on success and the exact PHP
error for the 65,538 unfinished blocks. The 1,280 raw-only cases start the
line comment suffix with CR or LF, or put `[` immediately after `#`.
The second byte can then be unrelated syntax.

`make php-lookahead PHP_CLI=/path/to/php` runs the visibility, contextual
word, property and ampersand probes below without executing any inputs.
PHP 8.5.3 supplies the raw kind and exclusive end. The Rust example
checks each row and forwards it to Lean. The driver also counts the
successful parse calls in each group and the distinct setter spellings.
In Spark job `php-aebc56-la03`, Rust and Lean matched 274,319 raw tokens.
PHP accepted 202,988 of those inputs in parse mode and preserved their
token arrays. Only PHP tested parser acceptance in this comparison.
`php-aebc56-laneg` confirmed rejection of a wrong token, a shifted end,
a truncated run and a duplicate replacing a setter capitalization.
Lean reconstructs each probe in order and checks its mode, start and
complete source. Intentional repeats include replacing a setter byte
with itself. Spark job `php-aebc56-seq01` detected a substitution in
each of the original five groups that preserved both counts. It also rejected
truncation and extra input. The parse flags come from PHP and Lean
checks their totals per group.

Spark job `php-aebc56-vis05` placed each visibility before a typed class
property. Rust first read the entire name and looked up simple spellings.
Only private, protected and public can extend to a setter visibility.
The ASCII fold preserves both parentheses and accepts no intervening
trivia. All 9,499 raw probes matched PHP on kind and exclusive end,
including 5,662 extended tokens and 576 longer identifiers or qualified
names. The 5,659 successful parse calls preserved the raw token arrays.
The comparison excludes diagnostics for the other inputs.

The lookahead for `yield from`, `enum` and ampersands requires its own
trivia grammar. A line must reach CR or LF, even across `?>`. Blocks
must close and neither kind can contain NUL. A newline immediately
after `#` can end the comment or count as its first body byte. The six
states preserve both choices. Spark job `php-aebc56-gapstudy` observed
that in `yield#\nfrom $x\nfrom $y` the token includes the second
`from`. Here `\n` represents a single LF.

Job `php-aebc56-gap01` placed each candidate between `$a & ` and `$b;`
in a PHP script. It tried every two-byte sequence excluding dollar
signs in four contexts. Each pair appeared alone, after `#` or `//`
with a final LF, and inside `/*` and `*/`. Another 16 inputs covered
edge cases. Only one dollar can occur after the ampersand.
Lean accepted the entire intervening span exactly when PHP reported
an ampersand before a variable, with 192,822 hits. All successful
`TOKEN_PARSE` calls gave the raw arrays. Parse errors were counted
separately without checking their diagnostics.

The executable specification stores six booleans after each byte.
An earlier function-valued representation timed out on the short probes
in `php-aebc56-gap03`. Job `php-aebc56-gap04` checked the record version
on 350,000 bytes of repeated hash and block comments, a complete and
an incomplete continuation, and the same 260,116 PHP probes.

`Lookahead.read` takes the offset and bytes after a recognized word or
single ampersand. The caller must handle longer names, `&&` and `&=` first.
The search considers every trivia prefix, including the empty one only
for an ampersand. It selects the rightmost qualifying suffix. A matching
`from` extends the token through the last letter. The enum and ampersand
cases keep the original end. An enum name starting with `extends` or
`implements`, ignoring ASCII case, leaves `enum` an ordinary identifier.

`Lookahead.longest_iff` characterizes the selected suffix and rule by
the greatest end offset among all competing matches. The enum rule
examines one name byte and the exceptions examine seven or ten bytes.
A nonempty sequence of trivia can end only in whitespace or a slash.
Consequently a later sequence cannot end inside either exception word
or an ellipsis. For `yield from` the comparison includes one delimiter
byte (the zero sentinel at EOF). The token excludes that byte.
`Longest.read_eq` gives the returned kind and end for any maximal
match. `no_candidate` accounts for searches without a match.

On Spark, `php-aebc56-look03` compared the kind and exclusive end with
PHP 8.5.3 on 4,704 inputs. Cases include every byte following `from`,
all capitalizations of the two excluded prefixes, simultaneous hash
comment endings, NUL, EOF, a variable and an ellipsis. All 1,121
successful parse calls returned identical token arrays to raw mode.
The remaining parse errors were outside this lexical comparison.

The [translated word search](../lean/Proofs/PHP/Words.lean) remembers
the latest eligible start until all trivia paths fail or the source
ends. Its proof covers arbitrary byte slices and starting offsets.
Spark job `php-aebc56-word03` repeated the 4,704 comparisons in Lean
and Rust. Rust checked both the original source and the suffix at
offset zero. The 789 yield and 3,109 enum inputs included 532 and
572 successful parse calls respectively.

`read_word` recognizes complete names before testing simple spellings
for keywords and contextual endings. In property mode a label wins
immediately, even before a backslash or `(set)`. A leading backslash
instead restarts the ordinary name rules. Spark job `php-aebc56-wrd04`
checked the Rust reader at the original offset and on the suffix alone.
All 100,652 token kinds and ends matched raw PHP, including 80,518
property cases. PHP accepted 60,379 inputs in parse mode without changing
the tokens. The full scanner must still enter and leave property mode.
In ordinary code it must give binary quoted strings and heredocs
priority over a single `b` or `B` label.

The expanded `php-lookahead` comparison includes all 100,652 of these
inputs. It now reads `yield`, `enum` and visibility names from their
first byte. It supplies property mode explicitly after `->` and `?->`,
including cases with intervening trivia and repeated operators. In
Spark job `php-aebc56-ctx02`, Rust and Lean matched 374,971 raw tokens
across ten groups. PHP preserved the token arrays for the 263,367
accepted inputs. Job `php-aebc56-ctxneg` caught a duplicate replacing
a nullsafe property case and a one-byte error in an absolute name end.

`make php-casts PHP_CLI=/path/to/php` checks all capitalizations with
and without surrounding spaces and tabs. It also inserts every byte on
either side of each lowercase name. Lean checks the ordered source bytes,
first kind, exclusive end, acceptance and cast diagnostics. In Spark job
`php-aebc56-cast02`, 1,393 of 7,984 probes began with a cast. The rest
began with a separate opening parenthesis. PHP preserved the raw arrays
on all 1,344 parse successes. Job `php-aebc56-castneg` caught a wrong
kind, end, diagnostic category and warning, a duplicate, truncation and
extra input.

The parser sees nested casts even when the first token is a parenthesis.
The probes checked the exact PHP message for 38 removed `(real)` casts
and 792 deprecation warnings for noncanonical aliases. They checked only
the exception class for the other 6,602 parse errors. PHP parses `(unset)`
but rejects it later in `zend_compile_cast`. The comparison stops before
compilation. Four separate PHP probes distinguish `(void)` in a `for`
initializer, update or nonfinal condition from its use as the final
condition or an echo operand. These context rules need full parser proofs.

Rust reads only spaces and tabs around the cast name. It selects a slot
by adding the first byte to five times the length, modulo 32. ASCII case
folding leaves the slot unchanged. Each occupied slot holds a seven-byte
array and an explicit width. The proof checks that all widths fit, that
every entry belongs to the specification and that every specified form
occupies its slot. Comparing the complete spelling rejects collisions.
The reader reports the raw token even for `(real)` and `(unset)`. The
caller must handle the diagnostic category at the appropriate stage.
Spark job `php-aebc56-castprep` checked both offsets for all 7,984 probes
in release Rust, including the category for all 1,393 hits.

The permanent comparison runs `read_cast` on the original input and
the suffix after the opening tag. Rust checks the raw token at both
offsets, including fallback to a single parenthesis. It forwards the
category to Lean. Job `php-aebc56-castd01` matched all 7,984 rows. Job
`php-aebc56-castdneg` caught all seven earlier mutations and a changed
category for `(unset)` with its raw token and span preserved. Only PHP
parses these programs. Lean predicts the outcome for the probe format.

Spark job `php-aebc56-whole03` compared Lean with PHP's `T_NUM_STRING`
at the start of an interpolated variable offset. All 67,869 widths agreed,
including 67,622 hits. Inputs included every byte pair after `0` and every
byte between nine stems and `1`. PHP preserved the raw token arrays on
all 729 parse successes, including all 281 complete numeric offsets.
The comparison excludes the value of the offset and parse diagnostics.
Offsets accept `08` and stop before the dot in `08.0`. Script number
classification and the implicit octal error remain open.

`make php-punct PHP_CLI=/path/to/php` probes the 26 one-byte spellings,
the attribute prefix and each two-byte prefix of a three-byte operator.
Each stem ends at EOF or precedes each of the 256 bytes. Two-byte stems
already occur as a one-byte stem with a following byte. Counting each
input once, Spark job `php-aebc56-pdneg` matched 8,793 raw punctuation
tokens in Rust and Lean. Eight short punctuation fragments parsed.
Another 450 inputs start with a comment, close tag, variable or floating
literal. The drivers check those kinds and ends separately. The ten
dot-digit cases use a test-only pattern. Number scanning remains open.
The scanner must dispatch those cases before falling back to fixed
punctuation. Resolve `&` only after excluding `&&` and `&=`.

Ten longer probes distinguish `(int)` from `(` and heredoc and nowdoc
headers from `<<`. The comparison executable uses the source bytes to
choose the longer token. Lean checks the raw PHP result and parse flag
alongside the shorter token returned by the fixed vocabulary. The cases
include a newline inside a cast, a longer name, three forms of quoting,
an invalid label, a truncated header and mismatched quotes. The driver
uses the production cast reader. Production heredoc scanning and the
full dispatch proof remain open.

The [fixture](../crates/seedbed_php/resources/punctuation.php) parses
with identical raw and `TOKEN_PARSE` arrays. PHP emits the first span of
each spelling and kind, including both `&` classifications and both
spellings of kind 371. Rust checks absolute and relative ends. Lean checks
the original bytes, span order and all 63 combinations exactly once.
The same Spark job detected switched parse flags, repeated short and
fixture cases, a moved start, a wrong kind, truncation and extra input.

The 36 longer spellings have 29 distinct two-byte prefixes. Spark job
`php-aebc56-opstudy` found that `(first * 64 + second) % 74` places them
in distinct slots. [The table proof](../lean/Spec/PHP/Full/PunctuationTable.lean)
requires both directions. Every nonzero result in a slot must be in the
vocabulary and every longer spelling must reach its designated result.
Checking both input bytes rules out false hits on other keys. For any table
meeting these conditions, selection agrees with trying lengths three and
two in order. A miss leaves just the one-byte lookup.

`make php-generate` derives the tables from the pinned grammar symbols,
adding the `<>` alias and a temporary byte code for `&`. Lean verifies
the actual translated arrays against the independent vocabulary and proves
the Rust result for every input and offset. Rust tests visit every byte,
every two-byte key, all 256 extensions of each three-byte operator prefix
and collisions with both bytes of the `?->` prefix.

Rust takes the byte offset immediately after a single `&`. Every eligible
suffix gives kind 409 with the same token end. This permits an early
return on the first dollar or ellipsis. Kind 410 means no match.
[The proof](../lean/Proofs/PHP/Lookahead.lean) covers the translated
transitions and the terminating loop at all offsets. Spark job
`php-aebc56-amp05` compared both full inputs and isolated suffixes
against PHP in the 260,116 gap probes and the 806 ampersand cases
from the lookahead probes. Respectively 196,208 and 17 also parsed.

On shared ARM64 Spark, `php-aebc56-ampbench01` measured seven samples
after warmup in the exclusive lane. Rust 1.96.0 used release, fat LTO
and one codegen unit. Querying every `&` after a PHP opening on 1,024
and 2,048 repeats of `&#\n#\n` took 7.31 and 29.20 ms at the median.
Appending `$x;` gave 7.30 and 29.24 ms. Repeating `& $x;` took 5.52 and
11.02 µs per pass averaged over 1,024 passes per sample. PHP raw
tokenization including array destruction took 2.72 and 10.73 ms on the
first pair. These are different operations. Both show quadratic work
on overlapping searches. The full scanner needs to share suffix results.

Spark job `php-aebc56-nmoracle2` compared Lean with PHP 8.5.3 on 132,623
raw probes. The label cases checked for a string token after `$x->` and
the variable cases for a variable token starting at the dollar. Each
considered all two-byte suffixes, including bytes above 127 and NUL.
The name probes covered `namespace\X`, `namespace2\Foo` and
`\namespace\Bar` in every capitalization of the word `namespace`.
The comparison checked presence, kind and exclusive end. The 70,685
cases consisting of a complete name, label or variable before the
semicolon also matched the full token arrays in parse mode.

The Lean kernel checks the translated byte classifier on all 256 values
in both positions. The scan proof uses the remaining byte count to show
termination. A variable consumes the dollar and at least one label byte.
An isolated dollar or one followed by a digit leaves the input untouched.
Spark job `php-aebc56-laboracle` compared both Rust readers directly with
PHP on 131,072 raw probes. The 69,142 complete labels and variables also
had identical PHP token arrays with `TOKEN_PARSE`.

Spark job `php-aebc56-nameoracle` repeated all 132,623 probes against
both Rust and Lean, including 1,551 name cases. A separator joins a name
only when followed by a label. A leading separator without a label is a
token of its own. Only a first label of exactly nine bytes that spells
`namespace` ignoring ASCII case can introduce a relative name.
The name reader treats an unqualified keyword as a simple label. The
script scanner still needs to classify it according to context.

Run `make php-names PHP_CLI=/path/to/php` with 64-bit PHP 8.5.3 to
compare all three readers. PHP emits the input bytes, start, token kind
and end. Rust checks each row before forwarding it to Lean. The target
adds four nullsafe property cases to the probes above, for 132,627 raw
and 70,687 parse comparisons. In `$x?->if\Then` the property ends at
`if`. Parse mode runs only for complete names, properties and variables.
On Spark, `php-aebc56-np02` also checked that both readers of the rows
reject a changed kind or end and that Lean rejects a truncated run.

`make php-keywords PHP_CLI=/path/to/php` checks the single-label
vocabulary against PHP 8.5.3. The Lean specification lists the lowercase
spellings independently. The probes read terminal names and numbers from
the grammar inventory and add `die` as an alias of `exit`. Only ASCII
letters change case. Each word followed by an underscore, zero digit,
byte 128 or byte 255 is an ordinary identifier.

Spark job `php-aebc56-kw02` matched all 20,124 raw probes and checked
the complete PHP token arrays with `TOKEN_PARSE`. The probes use an
enum declaration for `enum` and an empty payload for `__halt_compiler`.
All other words occupy a method name, where parse mode reports a string
token even for a keyword. Job `php-aebc56-kwneg` checked rejection of
a changed ID, a duplicate spelling and an incomplete run.

The packed key stores the first folded byte in the least significant
position and a one immediately above the last byte. The marker keeps
trailing zero bytes distinct. The length guard rejects inputs outside
2 to 15 bytes before packing. Spark job `php-aebc56-key01` compared both
Lean lookups with the same PHP probes.

Rust folds the input in reverse and searches a sorted table of packed
keys and external token IDs. The kernel checks that the translated table
is strictly ordered and contains exactly the pairs from the independent
vocabulary. Each search step preserves every possible hit in the smaller
interval. Spark job `php-aebc56-kroracle` matched all 20,124 probes with
Rust and confirmed that the generator detects changes to a key or ID.
The `php-keywords` target now sends the PHP rows through Rust before
checking both Lean lookups. Spark job `php-aebc56-kp01` ran it alongside
`php-names` and tested the comparison driver with
`cargo test --locked -p seedbed_php --example php_names`.
Each of the 320 distinct near misses must use a lowercase inventory
spelling with one of the four suffixes. Job `php-aebc56-miss01` checked
rejection of an empty spelling and a substituted identifier.

Candidate lookup takes a single spelling. The scanner must still combine
it with the lookahead, the three visibility suffixes `(set)` and property
context. The specification of parser feedback and the halt payload
remains open.

`parse_full_derivation` connects every success of the translated initial
parser to the full grammar. It decodes the Rust rows and expands the initial
tree into numbered productions, preserving operator grouping. The resulting
tree derives exactly the projected initial scan from the augmented start,
including EOF at the source length. This proves inclusion in the context-free
grammar. It makes no claim about the full scanner, LR selection or rejection
of files outside the initial fragment.

On Spark, `php-aebc56-ref01` ran `make php-reference` with the PHP 8.5.3
sources and GNU Bison 3.8.2. The Lean kernel checked 3,410 equalities
against the fresh report. These cover 635 rules, 185 priority slots,
all 413 external numbers including gaps, and all 2,177 reported conflicts.
Lean selected 1,237 shifts, 899 reductions and 41 nonassociative errors.
In a separate in-memory copy, `php-aebc56-refnegative` changed rule 448,
moved the integer token from 260 to 38 and swapped a shift with a reduction.
Lean rejected all five affected equalities. This comparison assumes the
reported conflict sites.
Proving their completeness, the LR states, lookaheads, transitions and table
encoding, and tracking witnesses and near misses per rule remain open.

`Initial.derives` equates the complete projected stream, including EOF, to a typed tree's
terminals. Products can occur inside sums. A sum cannot be a product operand.
A literal semicolon before a closing tag leaves an empty statement. A closing tag
immediately after the expression terminates the echo. A scanner result of `none`
means the input is outside this fragment. It makes no claim about PHP rejection.

`Initial.parse_iff` proves that the executable Lean parser returns a tree exactly
when `Initial.derives` holds for that tree. Each successful transition extends
the terminal sequence by one token. Conversely the parser consumes every product,
sum and statement with its prescribed grouping. A successful file has exactly
one tree. An unsupported lexical feature has its own error. A syntax error
reports the unexpected projected token, its byte span and the expected category.
For example `<?=+1?>` is valid PHP but unary plus has no initial derivation.

The initial encoding visits subexpressions before their operator. A product by a
single digit stores the star and the right operand together. An echo has a header
row before its expression and a terminator row after it. The decoder recovers a
given tree if and only if its input is that tree's encoding. This includes all
byte positions. The row count never exceeds the number of projected terminals.

The compact parser needs only the phase and at most two pending operator offsets.
It emits the pending addition when it sees the next plus or terminator. A pending
addition reserves one row. Each step needs at most one new row after accounting
for this reservation, even when the terminator emits both an addition and an echo.
The Rust transition consumes one projected terminal, with an explicit start
offset, and emits zero, one or two rows. A row uses at most three machine words.
The proof also covers malformed spans, including reversed offsets.

`parse_tokens` accepts the raw token slice without an explicit EOF. It advances
the start offset even for ignored whitespace and long opening tags. It projects
an echo tag to echo and a closing tag to a semicolon, keeping their full spans.
The loop proof relates every remaining suffix to the independent parser with
EOF at the last supplied end offset, or zero for an empty slice.

The source entry point scans the whole input before parsing. Unsupported input
therefore takes priority over an earlier syntax error. The proof identifies
the end of the last raw token with the source length. For every byte slice
and statement list, `parse_derives` proves that Rust returns rows decoding to
that list exactly when the source derives it. The two concrete witnesses cover
`A<?php echo 1 + 2 * 3; ?>B` and `A<?=1+2*3?>\r\nB`. A Rust stress test parses
100,000 repetitions of `+2*3` after `<?=1` and releases all 300,003 rows without recursion.

On Linux ARM64, Lean 4.36.0 checked [the examples](../lean/Spec/PHP/Examples.lean).
An additional one-off probe compared Lean directly with PHP 8.5.3 on the four files,
all 256 single-byte suffixes of `<?php` and 240 mixed inputs crossing eight cases of
the long tag with five whitespace endings and six closing tag suffixes. With short
tags disabled, `token_get_all` agreed on all 500 raw streams and all 499 successful
`TOKEN_PARSE` streams, including kinds and byte spans. `<?=?>` raised an unexpected
semicolon on line one. PHP omits the synthetic EOF. Neither mode provides the syntax tree.

The Rust closing-tag test checks each possible byte pair both as the entire input
and after a closing tag at a nonzero offset. A separate PHP 8.5.3 probe checked the
same expected closing width after `<?=1?>` with all 65,536 suffixes in both modes.
The progress theorem gives a lower bound of two and an end within the original slice.

With a leading zero byte in HTML, a PHP 8.5.3 probe checked 2,064 long tag cases
in both modes. Each capitalization was followed by EOF, a final CR or one of all
256 bytes followed by LF. The echo tag in `x<?= 0?>` left the space for the next
token. The Rust tests check these boundaries at an offset and include near misses.

The HTML tests put each possible two-byte prefix before `<?=` and `<?ph`. In a
separate probe PHP 8.5.3 returned those same HTML spans with `<?=0?>` and `<?ph`
in both modes. The Rust scan returns the original offset for an immediate opening,
EOF or a position beyond EOF. It advances on nonempty HTML.

The whitespace probe put each possible byte pair and a line feed after `<?=0;`.
In all 65,536 raw streams the next token was whitespace exactly when the prefix
started with space, tab, CR or LF. Each such token covered the maximal run. Six
accepted files with whitespace on both sides of `0;` agreed in both PHP modes.
Rust unit tests check the endpoint at a nonzero offset for all the same byte pairs.

The initial echo recognizer requires EOF, whitespace, `+`, `*`, `;` or a closing
tag immediately after the word. Other boundaries such as a quote or a comment
remain outside this fragment. PHP 8.5.3 identified all 16 case variants of
`echo` as keywords and the corresponding `echo1` variants as identifiers in
both modes. All 1,793 supported two-byte suffixes preserved the raw echo token.

The initial Rust token stores its kind and exclusive end. The caller supplies the
start offset. A layout test bounds the token by two machine words. Outside PHP
each read before EOF advances within the slice. At or beyond EOF the token has
zero width at the requested offset.

Of the 65,536 two-byte script inputs, 1,859 start with a token in the initial
fragment. PHP 8.5.3 matched its expected raw kind and bytes in a separate probe.
It kept `++`, `+=`, `**` and `*=` intact. The probe also checked each digit
followed by addition or multiplication in 20 complete files in both modes.

The scanner stores one token per nonempty span. The Lean view recovers the
start from the previous end and appends EOF at the final byte offset. The loop
proof bounds the token count by the consumed byte count and shows that extending
the vector preserves the entire decoded prefix for any continuation.
The scanner and parser proofs use the Aeneas vector model for tokens and
rows. It assumes allocation succeeds and does not account for the allocator's
byte capacity limit.

Spark probe `php-aebc56-scan04` compared release Rust with PHP 8.5.3 by token
name or punctuation, start and exclusive end. The 73,995 inputs include all
73,728 combinations of eight long tag spellings, six separators, six closing
suffixes, sixteen echo spellings and sixteen arithmetic groupings. Another
256 inputs vary the HTML byte around an echo tag. Eleven cases cover the mixed
examples, adjacent tags, binary HTML, empty input, unary plus and syntax errors.
PHP returned identical tokens in both modes for 73,991 inputs. Only the raw
mode returned tokens for `<?=?>`, `<?=1* *2?>`, `<?php echo 1` and `<?=1+*2?>`.
These comparisons exercise lexing. They do not establish parser acceptance.

Spark probes `php-aebc56-fileoracle` and `php-aebc56-file06` replayed the same 73,995 PHP raw streams
against the Bison XML automaton, checking the right-hand symbols on each
reduction. It projected literal, multiplication, addition and statement
reductions to the initial row format. Release Rust matched all 73,989
in-fragment trees including operator positions, statement boundaries and
empty statements. The four PHP errors above agreed on the unexpected
semicolon, star or EOF. Rust matched the spans from the automaton. PHP
reported line one and no byte range. Its missing terminator message also
allows a comma. The two other files, `<?=+1?>` and `<?=1+ +2?>`, parsed in
PHP and Bison. Rust expected an integer at the unary plus in each file.
None of these probes executed the analyzed programs.

A separate probe replayed the GNU Bison 3.8.2 XML automaton for the pinned grammar
on all 16 ways to put `+` and `*` between five digits in an echo tag. Lean checked each
resulting tree against `Initial.derives`. These examples leave the general LR proof open.

`make translate-php` extracts [the Rust crate](../crates/seedbed_php) with Charon and
generates [its Lean model](../lean/SeedbedPHP) with Aeneas. `make verify-php` checks
translation drift and builds the model, specification and proofs. Production coverage,
exact diagnostics, PHPT and project comparisons, and proofs for the full scanner and
parser remain open.

## HTML scan measurement

On Spark Linux ARM64, `php-aebc56-htmlbench02` compared the release `html_end`
with a loop calling `opening` from `fe2dd085` at every byte. Rust 1.96.0 used
optimization level 3, fat LTO and one codegen unit. Each pattern filled 1 MiB,
truncated to size, followed by `<?=1?>`. Both scans had to return exactly 1 MiB.
The table gives median MiB/s over nine alternating samples of eight scans after
warmup. Each scan borrows the input and returns a single offset without allocation.

| Repeated bytes | Every byte | `html_end` |
| --- | ---: | ---: |
| `abc` and a space | 705.5 | 3711.0 |
| `<p class="name">text</p>` and LF | 711.1 | 2861.9 |
| `<?phpX<` | 690.5 | 1997.6 |

The comparison ran single-threaded in the exclusive benchmark lane on a shared
host. Peak RSS of the whole process including the input was 2,628 KiB.

## Initial file scan measurement

Spark job `php-aebc56-scanbench01` ran single-threaded on the same host in the
exclusive lane with the same Rust settings. PHP 8.5.3 CLI used `-O2` and short
tags off. Each process warmed up once. The medians cover nine samples of four
raw scans including result destruction. RSS is the process peak in KiB.

| Repeated input | Bytes | Tokens | Rust MiB/s | Rust RSS | PHP MiB/s | PHP RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `<p><?php echo 1 + 2 * 3; ?></p>` and LF | 1,048,576 | 524,289 | 1113.2 | 10,948 | 38.9 | 121,076 |
| `<?=1+2*3?>` | 1,048,570 | 733,999 | 1064.4 | 14,140 | 33.5 | 141,580 |

Rust returned 16-byte tokens in a vector with capacity 1,048,576 in both cases.
PHP's `token_get_all` materialized text and arrays and supports the full language.
The synthetic inputs exercise only the initial fragment.

## Initial file parser measurement

Spark job `php-aebc56-filebench01` used the same release settings, inputs,
exclusive lane, sampling and units. It ran the previous Rust scanner binary,
then Rust `parse` and PHP 8.5.3 `token_get_all` with `TOKEN_PARSE` in separate
processes, including destruction. Rust returns a flat tree after scanning.
PHP parses the full language and returns token arrays with text.

| Input | Rust scan MiB/s | Rust rows | Rust parse MiB/s | Rust parse RSS | PHP MiB/s | PHP RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mixed | 466.5 | 262,145 | 114.6 | 17,012 | 31.3 | 138,564 |
| Dense | 1077.8 | 629,142 | 72.7 | 28,856 | 23.1 | 171,996 |

Rust retained 24-byte rows with capacities of 524,288 and 1,048,576 respectively.
The unchanged scan binary varied from 1113.2 to 466.5 MiB/s on mixed input
between sessions. Runs were single-threaded without CPU affinity on the shared
ARM64 host. These observations cannot isolate the cost of tree construction.
Project throughput and retained memory on real files remain unmeasured.

## Punctuation measurement

Spark jobs `php-aebc56-pdprep` and `php-aebc56-pdbench` used rustc 1.96.0
on shared Linux ARM64 with optimization level 3, fat LTO and one codegen
unit. The single-threaded timing ran in the exclusive lane without CPU
affinity. After checking all 63 answers and warming up, `read_punctuation`
at `a4099acc` took 5.70 ns per call on the 449-byte fixture. This is the
median of nine samples, each traversing the 63 known offsets 32,768 times.
Peak process RSS was 1,496 KiB. The reader borrows the input. This measures
repeated lookup on a small file and excludes locating token starts.

The existing initial scanner still uses its own rules. On 40,000 copies of
`A<?php echo 1 + 2 * 3; ?>B` it returned 640,001 tokens from 1,040,000 bytes.
Each run measured nine samples of four scans including destruction after
warmup. In forward order the median was 2.121 ms at `425e91be` and 1.263 ms
at `a4099acc`. In reverse order it was 1.325 ms at `a4099acc` and 1.204 ms
at `425e91be`. Peak process RSS ranged from 12,504 to 12,516 KiB. The
timings do not show a consistent change.

## Cast measurement

Spark jobs `php-aebc56-castprep` and `php-aebc56-castbench` used the Rust
sources in `8b9cd5b3`, rustc 1.96.0, optimization level 3, fat LTO and a
single codegen unit. Timing ran single-threaded in the exclusive lane on
shared Linux ARM64 without CPU affinity. After a warmup, the median of
nine samples was 11.83 ns per call on all 7,984 probes repeated 128 times
per sample. For the 1,393 hits repeated 512 times it was 8.18 ns per call.
The process peaked at 2,628 KiB including the input sets. Calls use a
known starting offset. These numbers exclude finding cast positions.

The initial scanner still uses its own rules. With the same 1,040,000-byte
mixed input and method as the punctuation comparison, both builds returned
640,001 tokens. The median was 2.130 ms at `8ce82356` then 2.097 ms at
`8b9cd5b3`. Reversing the order gave 0.971 ms then 2.133 ms. Peak process
RSS ranged from 12,500 to 12,516 KiB. The two runs of the new binary
varied too much to attribute a speed change to this work.

## Reference inputs

SHA-256 of the original [PHP 8.5.3](https://www.php.net/releases/index.php?json&version=8.5.3) sources

| Input | SHA-256 |
| --- | --- |
| [Scanner](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_scanner.l) | `5e178b9e0a4f865a423a098ac97ba5fc04ef2f68503382e18599d89d9ad8d15b` |
| [Grammar](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_parser.y) | `f108f2c2ff4c98c68b6478e7fbdebc16d8afb8bbbc3ae6079e5b285b448dac0c` |
| [Tokenizer](https://github.com/php/php-src/blob/php-8.5.3/ext/tokenizer/tokenizer.c) | `ed13631de3ab7a43d9f62abfdb9f9729ba01cdbfad610f74d5c5853125bf5460` |
