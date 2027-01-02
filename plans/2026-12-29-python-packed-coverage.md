# Packed Python coverage

This report follows the [roadmap](2026-12-29-python-packed-roadmap.md).
The reference commit is `032e901c01e9d22a8f0d283a73636ca0d2176f73`,
tree `abc0fbd23c6ac76ce3fa3545474ff019bd276780`.

## What the reference covers

The grammar inventory contains 199 rules. The two pending lists are empty.
`Spec.check` orders mixed bytes, conversions, escapes, integer length,
invalid fields, future features and complex patterns. In particular, the
field check belongs between the literal checks and the two tree checks.
The earlier six-check description omits this step.

The reference parser copies significant tokens into a second vector, reserves
`n + n / 8` full nodes for `n` significant tokens and initializes a 20-byte
memo row at each position. The primary and expression slots occupy 16 bytes.
The other 4 bytes select an optional 96-byte row for the remaining rules.
The initial side allocation reserves `n / 4` such rows. Reserved capacity,
initialized bytes and peak resident memory measure different costs.

The parser already skips some impossible alternatives, uses a cache for
single arguments and tracks whether a tree may contain patterns. The lexer
already checks blocks in UTF-8 validation, indentation and triple-quoted
strings. Measure new work against these paths.

## Evidence for changes

Each row concerns a change relative to the reference. A contract in this
table is a requirement until the proof column identifies its witness.

| Area | Required result | Rust | Lean proof | Tests and measurements |
| --- | --- | --- | --- | --- |
| Number boundaries | Same end or lexical error for every suffix | Retained the original scanner after three trials | Original `end_of_number_eq` and `lex_decimal_eq` | Added byte, keyword, integer and CPython token tests |
| Memo | Eight bytes per common row, lossless promotion and sharing | Two 32-bit words, shared answers and full rows for exceptions | `direct_code_spec`, `decode_direct_spec`, `write_direct_spec`, `promote_spec`, `extra_index_spec`, `memo_get_exact`, `memo_put_frame` | Boundary and stack tests, differential runs, shadow table and timings below |
| Token storage | Twelve bytes per common token, exact filter and wide spans | `PackedTokens` retains all tokens and falls back on either wide endpoint. `into_significant` filters both stores | `narrow_spec`, `push_value`, `from_tokens_spec`, `all_narrow`, `get_spec`, `round_trip`, `restore_spec`, `into_significant_spec` | Boundary tests and 47,649,545 token comparisons. Conversion and parser trials below |
| Tree storage | Thirty-two bytes per common node, stable IDs and side tables | Open | Open | Open |
| Reuse | Same outcome from fresh or previously used storage | Open | Open | Open |
| Scanner | Exact token sequence, offsets and first error | `tokenize_packed` writes rows directly. Both modes dispatch common punctuation in `lex_token` | `dispatchOperator_eq`, `lex_token_step`, `scan_correct`, `tokenize_packed_count`, `tokenize_packed_correct`, `tokenize_packed_eq` | Both modes on lexer tests, differential inputs and six corpora. Block scanning trials below |
| Expressions and calls | Same precedence, probes, state and depth behavior | Open | Open | Open |
| Statements and assignments | Same alternatives and resource failures | Open | Open | Open |
| Check filtering | Same first failure, including offset | Reuse the parser's significant tokens for the seven checks | `check_tokens_filtered`, `check_parsed_filtered`, `filtered_calls`, `parse_significant_correct` | Trivia between tokens and after EOF, competing failures, wide spans |
| Public composition | Full decoded results, errors and downstream access | `tokenize_packed` and `parse_checked_packed` return the existing tree through an opt-in path. Compact tree access remains open | `restored_calls`, `tokenize_packed_eq`, `parse_checked_from_tokens_eq`, `tokenize_then_parse_checked_packed_eq` | Raw parser and check results, all 199 rule entries on small inputs |

## Reference measurement

The ARM64 Linux build uses Rust 1.96.0 with the repository's ordinary
release profile. No profile training is used for this baseline.

```sh
cargo build --locked --release -p seedbed_python --example bench
python3.14 tools/perf/proof_size.py
bench="$PWD/target/release/examples/bench"
git clone --depth 1 --sparse --filter=blob:none --branch v3.14.10 \
  https://github.com/python/cpython.git "$inputs/cpython"
cd "$inputs/cpython"
git sparse-checkout set Lib
test "$(git rev-parse HEAD)" = b703b2c5e704341d61e367b9b940b77ed11dded0
git ls-files 'Lib/*.py' | LC_ALL=C sort | taskset -c "$cpu" "$bench" 7
```

Run from the reference checkout with `inputs` set to an absolute scratch
directory and `cpu` to an available logical CPU. The full source checkout
of `Lib` includes tests omitted by some Python distributions. The reference
executable occupies 742,344 bytes on disk. Its SHA-256 is
`ab12b4c688318d84ddb821e00fc50e2e8bf13d114ce577edb9a973587021e06b`.
The source inventory counts lines in tracked files, including tests in
the Rust source modules and generated grammar in the specification.

| Python component | Files | Lines |
| --- | ---: | ---: |
| Rust source | 33 | 22,849 |
| Lean specification | 27 | 7,917 |
| Lean proofs | 716 | 123,177 |
| Generated Lean model | 2 | 37,720 |

The stage driver holds accepted sources in memory and times destruction
inside each repetition. Its independent `check` stage examines a supplied
tree. The whole stage can use the parser's pattern flag. These stages
need not add up to the whole. Use the streaming project driver for peak
RSS and comparisons between parsers.

On 2026-12-29, the DGX Spark run on logical CPU 19 accepted 1,866 of
1,873 files in path order, totaling 36,995,931 bytes and 6,495,459
tokens. The machine was shared. The one-minute load average was 42
at the start of the job on 20 logical CPUs. These seven observations
locate costs and do not establish a speedup.

| Stage | Minimum ms | Median ms | Maximum ms |
| --- | ---: | ---: | ---: |
| Tokenize | 74.36 | 74.84 | 82.25 |
| Parse supplied tokens | 109.87 | 113.76 | 121.93 |
| Check supplied tree | 17.10 | 17.20 | 19.01 |
| Tokenize and parse checked | 200.29 | 202.58 | 210.28 |

On this target `size_of` gives 24 bytes for `Token`, 80 for `NodeKind`,
96 for `Node` and 128 for the `Tree` header. The two token vectors and
the node reservation account for substantial space even before any
memo or list allocation. Count wide exceptions in any layout comparison.
The pinned Charon and Aeneas run reproduced both tracked Python Lean
files exactly. Translation alone does not check the proofs.

The reference commit with this report, `a46ffce9`, passed the full
pre-commit hook on Spark. The CPython oracle matched 67 sets of token
spans and 1,915 trees. Both implementations refused 74 token fixtures
and 884 tree fixtures. The final Lake build completed 9,812 jobs with
warnings treated as errors. With dependencies cached and no prior local
proof build, the whole hook took 3 h 7 min 39 s on two CPUs. That time
includes both languages, regeneration, comparisons and tests.

### Streaming qualification

The project drivers use ordinary release builds from
`tools/perf/projects/Cargo.toml` with its lockfile and no training.
Seedbed occupies 740,512 bytes and Ruff 0.0.15 occupies 1,921,808 bytes.
The SHA-256 digests in that order are
`c52fb9df86a34125efc508fa43d961e762b63139b3220ff941b5f1ec5cda618e`
and `be33e7cbe378a6d44e16653c2de1b2721a6757dc936d47b5a52425627f75d9cd`.

All five project inventories matched the digests in `projects.py`.
Both parsers rejected the intentional syntax error in Django. Both
rejected the ISO-8859-1 and KOI8-R modules and the two bad syntax files
in the standard library. Seedbed also rejected `bad_coding.py`,
`bad_coding2.py` and `coding20731.py`. The table uses only the common
files. Adding one EOF token per file to Ruff's counts gave the same
token totals in every corpus.

On Spark CPU 19, `projects.compare` warmed up both drivers and rotated
their order in two fresh-process rounds in path order. Times include
destruction and exclude reading the source. RSS is the median process
high-water mark. Two rounds establish the workloads for later comparisons.

| Corpus | Files | Bytes | Rust ms | Ruff ms | Rust KiB | Ruff KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CPython Lib | 1,866 | 36,995,931 | 206.98–209.00 | 256.86–257.04 | 15,564 | 8,094 |
| Django | 2,817 | 17,949,189 | 105.02–105.31 | 120.97–122.29 | 10,460 | 5,948 |
| pandas | 1,416 | 20,540,030 | 132.34–134.42 | 158.71–158.81 | 8,700 | 5,004 |
| SymPy | 1,572 | 26,377,673 | 186.36–191.38 | 239.44–239.64 | 23,418 | 11,736 |
| PyTorch | 3,985 | 75,526,658 | 434.25–438.88 | 523.84–524.32 | 31,680 | 13,752 |
| Home Assistant | 15,078 | 90,592,125 | 452.89–463.37 | 591.65–599.44 | 10,476 | 5,260 |

With Valgrind 3.22, `tools/perf/compare.py` measured 9,352 allocations
and 12,562,052 bytes for one repetition of all four stages after
subtracting startup. Its sample is `ast.py`, `tokenize.py`,
`collections/__init__.py` and `json/decoder.py`. On those four source
files the streaming Rust driver used 9,888,473 Callgrind instructions.
Among individually visible functions, name scanning took 6.68%, operator
scanning 4.09% and node insertion 3.20%. Inlining left 24.17% attributed
to `main`. These shares describe this sample and build only.

## Number boundaries

The ordinary end of a number is EOF or a byte outside the ASCII name
continuation set. Only a possible continuation needs the eight keyword
probes. `Spec.Lexical.keyword_after_number` distinguishes complete words
(`and`, `else`, `for`, `not`, `or`) from prefixes (`if`, `in`, `is`).
The reference model in `NumberModel.lean` checks the keyword first.
The first trial reversed the order of those tests. The second also
returned directly from `lex_decimal` through `end_of_number` after
checking leading zeros when the next byte was outside `.eEjJ`. The
third added `#[cold]` and `#[inline(never)]` to `keyword_follows`.

The first two trials passed `lake build --wfail Proofs.Lexical.NumberScan`
after Charon and Aeneas translation. The revised `end_of_number_eq`
proved equality through `specEnd`, which is injective on the returned
end or lexical error. The second trial also proved the direct exit in
`lex_decimal_eq` and the bounds in `lex_decimal_spec`. With imports
cached, the two changed proof modules took 8.4 and 5.6 seconds on Spark.
The third trial measured compiler hints only. It had no separate proof.
The committed implementation and proofs stay at the reference version.

The unit cases exercise the boundary helper on EOF and all 256 bytes,
then exercise the whole number scanner on the eight keywords followed
by punctuation, letters, digits, underscores and a non-ASCII letter.
They distinguish a leading zero error from a valid float or imaginary
number and check that an error points to the first zero.
The tokenizer fixture `numbers_keyword_after.py` checks how scanning
continues after these numbers, including the byte ranges of longer names.

An isolated probe compared `lex_number` with the reference at byte 3
after `π=`. Append every byte string of length zero, one or two to each
of these prefixes, including bytes that would fail UTF-8 validation.

```text
0 00 1 1_000 0x_a 0o7 0b1 0b2 0X 0__ 02 3.4 .5 2j 2e 2.e- 3E+4 1.2e0J
1and 1else 1for 1not 1or 1if 1in 1is
```

In both proved trials all 1,710,618 calls agreed on the end byte or on
`UnexpectedByte` and its offset. This exercises the scanner below the
UTF-8 check.

### Measuring the number scanner

The first candidate changed just the order of the two boundary tests.
With the same untrained release profile on CPU 19, the four-file DHAT
sample used 30,529,184 instructions, down from 30,551,236. Allocation
counts, allocated bytes and executable sizes stayed the same.

The first stage run had a reference outlier of 1,751 ms on the
standard library. For the repeat, warm each stage executable once,
then run three repetitions per fresh process in order ABBA BAAB.
A is the reference and B the candidate. The numeric input is 4,096
copies of the following line, each with a final LF.

```python
x = [0, 7, 42, 0x7, 1_000, 2.75, .5j, 1e5, 65_536, 18, 1234567]
```

Median tokenization on that input fell from 0.546 to 0.535 ms.
On the standard library it went from 73.94 to 74.16 ms. For the
streaming comparison run `projects.compare` for six rounds in path
order on the same common files as above. Sum the six corpora in each
round and compare each sum with the reference from that round. The
median elapsed time change was +0.44%, ranging from −1.23% to +1.47%.
The isolated branch reorder gave no clear overall gain.

Each trial below used a fresh matched reference run. Negative values
mean less time. The last column is the range of paired changes over the
six rounds of the streaming comparison.

| Trial | Lib tokenize | Numeric tokenize | Six corpora median | Six corpora range |
| --- | ---: | ---: | ---: | ---: |
| Byte first | +0.29% | −2.02% | +0.44% | −1.23% to +1.47% |
| Also skip float probes | +1.04% | +1.85% | −0.67% | −1.27% to +0.47% |
| Also isolate keyword probes | +1.05% | −6.54% | +0.03% | −1.02% to +0.81% |

Neither later trial changed the DHAT allocation count or total. In both,
even the fastest standard library tokenization took longer than the
slowest reference tokenization. For example, with the compiler hints
the ranges were 74.21–74.63 ms and 73.34–74.07 ms respectively. None
of these trials justifies replacing the standard path. A separate packed
batch scanner can test direct digit dispatch before the number parser.

## Memo table

`LogicalRow` gives the result for each of the 14 memoized rules.
`MemoTable.val` supplies the token position when decoding each row so
that a compact entry can store a relative length. The original
layout ignores this argument and keeps the absolute end.

`memo_get_exact` still characterizes reads at any position, including
out-of-bounds reads, without assuming valid storage. On a valid table
`extra_index_spec` proves that allocating an extra row preserves all
logical entries. `memo_put_stored` changes only the requested position
and rule. These statements apply to both layouts through their respective
decoders.

The [entry model](../lean/Proofs/Parser/MemoCode.lean) reserves zero
for an unknown result and one for a failed match. A match uses
`2 + 1024 * node + (end - pos)`. To keep a complete block of lengths
for each node, encode directly only for node IDs below 2,097,151,
lengths from 0 to 1,023 and positions within the existing parser
limit. Earlier ends and larger values select the side table. This
position is a token index. Byte offsets do not enter the encoding.

`encode_cases` proves that every entry either requests a spill or
fits below 2³¹ and decodes exactly. `shared` proves that equal direct
codes at the same position denote equal results. `decode_bounds`
covers arbitrary words, including ones no encoder emits. In particular
any decoded match has an end below 4,294,967,294, the limit for storing
an end in the original slot. The examples check the last full block,
the length boundary, an earlier end and out-of-range positions and IDs.

### Two-word trial

The first Rust trial uses an eight-byte `MemoRow` for `Primary` and
`Expression`. A high bit in the primary word switches the whole row to
wide storage. The second word then holds a zero-based index into a vector
of 112-byte rows. The new row receives both direct answers and twelve
unknowns before the update. Each position can promote at most once.

On Spark, Charon and Aeneas translated the trial in `py-aebc56-memorust`.
The generated functions took 293 seconds to build. The focused build
`py-aebc56-memoproof3` checked the following results with warnings as
errors.

* `direct_code_spec` and `decode_direct_spec` relate the translated
  encoder and decoder to the entry model for arbitrary inputs.
* `write_direct_spec` describes every successful inline write.
  `stored_direct` rules out a loss when a direct answer moves to a slot.
* `promote_spec` establishes equality of the complete logical rows.
  `extra_index_spec` extends this to the table and preserves the
  ownership and bounds of every link.
* `memo_get_exact` and `memo_put_stored` establish reads and updates at
  the boundary used by the grammar proofs. The original end limit applies
  to the wide slots. No new limit applies to a file or a byte span.

The 266 library tests passed, including a 1,027-token primary chain
that grows through the spill boundary. Fresh rows exercise a high node
ID, an earlier end and a length of 1,024 in either order of the two rules.

An untimed differential build on Spark (`py-aebc56-memobuild2`) added
only `Debug` derivations to private copies of the reference and candidate
public types. It compared the complete printed representations of
`tokenize`, `parse`, `check` on successful trees and `parse_checked`.
This includes speculative nodes, list buffers, byte spans, error variants
and offsets. They agreed on the six accepted file sets, all 2,940 Python
fixtures and 368 adversarial cases. For tokenizable fixtures up to 4,096
bytes the comparison also included `parse_rule` under all 199 rules.
The adversarial cases include deep nesting, chain lengths around the
relative length limit, malformed calls and decimal digit limits.

A separate instrumented build checked all 14 reads at each updated
position after each write and at every position after parsing. The flat
reference stored an ordinary slot per rule. The 41,647,199 writes over
43,788,502 significant positions agreed. The last column below simulates
the sharing policy in `tools/perf/packed/memo.rt` in write order. It keeps
a pending `BitwiseOr` in an empty second word if the code fits 30 bits
and shares it with `Expression` only on complete equality. Later writes
can still require promotion.

| Corpus | Significant positions | Original wide rows | Two-word wide rows | Simulated with sharing |
| --- | ---: | ---: | ---: | ---: |
| CPython Lib | 6,073,369 | 222,107 | 222,107 | 119,592 |
| Django | 2,801,577 | 98,786 | 98,786 | 69,445 |
| pandas | 3,717,046 | 175,840 | 175,853 | 104,380 |
| SymPy | 5,529,034 | 419,811 | 419,868 | 161,487 |
| PyTorch | 12,179,552 | 529,909 | 529,954 | 303,393 |
| Home Assistant | 13,487,924 | 819,022 | 819,108 | 470,327 |

Across files, the final initialized lengths times element sizes total
1,093,255,640 bytes for the reference and 604,063,728 for the two-word
trial. Sharing would give 487,913,904 bytes. These totals exclude unused
capacity and count each row once even when updated many times.

On the four-file DHAT workload the trial kept 9,352 allocations and
reduced the total from 12,562,052 bytes to 12,135,560. The streaming
executable shrank from 740,512 to 740,112 bytes. Callgrind instructions
on the streaming sample increased from 9,888,473 to 10,392,966.

### Cost of writes

`py-aebc56-memomatrix` compared untrained release builds on Spark CPU 19
in the exclusive benchmark queue. Each of ten rounds rotated all five
streaming executables in path order after one warmup. Add the times of
the six corpora in each round, then divide by the reference for that round.
The times include destruction. In the separate ABBA BAAB stage test on
the standard library, the two-word trial raised median parse time on
supplied tokens from 108.20 to 124.08 ms.

| Variant | Median total ms | Median time change | Range of paired changes |
| --- | ---: | ---: | ---: |
| Reference | 1,515.89 | — | — |
| Two words | 1,612.47 | +6.36% | +4.68% to +7.63% |
| Reserve one wide row per eight positions | 1,621.83 | +6.68% | +5.19% to +8.64% |
| Also inline five helpers | 1,533.06 | +1.25% | −0.68% to +1.92% |
| Also move wide writes to a separate function | 1,531.26 | +1.00% | −0.90% to +2.20% |

Only 313 files needed more than one wide row per eight positions.
The five helpers were `memo_get`, `memo_put`, `direct_code`,
`decode_direct` and `write_direct`. Forcing these calls inline reduced
Callgrind instructions from 10,392,927 to 10,095,236. Median peak RSS
with inlining fell on every corpus, including 31,680 to 28,724 KiB on
PyTorch. Moving the wide write out of line increased the instruction
count to 10,137,270. All three additional trials passed the 266 library
tests in a separate copy of the Rust source.

The next Spark run, `py-aebc56-memotrials`, rotated seven executables
over seven rounds with the same scope. Each alternative started with
the five inlined helpers and the smaller reservation. The fixed-rule
trial also inlined `remember`, `left_recursive` and `grow`. The match-first
trial tested for a code of at least two before testing for a failure.
The cold trial moved `extra_index` out of line on top of that change.
Sharing used the two tags for `BitwiseOr` and equal answers described
above. The combined trial used all these changes.

| Variant | Median total ms | Median time change | Range of paired changes |
| --- | ---: | ---: | ---: |
| Reference | 1,520.60 | — | — |
| Five inlined helpers | 1,532.66 | +0.79% | −0.43% to +1.38% |
| Fixed-rule calls | 1,517.94 | −0.15% | −1.21% to +0.36% |
| Match first | 1,539.21 | +1.18% | +0.31% to +2.06% |
| Match first and cold allocation | 1,525.03 | +0.18% | −0.55% to +1.07% |
| Sharing | 1,538.19 | +1.16% | +0.48% to +1.84% |
| Combined | 1,512.43 | −0.60% | −0.77% to +0.24% |

The fixed-rule trial took 9,952,390 instructions in the same four-file
sample. Its median peak RSS fell on all six corpora. Its elapsed time
on pandas rose in every round, with a median increase of 2.09%.
The combined trial also slowed pandas in all seven rounds. The totals
alone do not establish a general speedup.

### Choosing the reservation and inlining

The eight-round follow-up, `py-aebc56-memotune`, used the same rotation
and workloads. Forcing only `memo_put`, `grow` and `remember` inline
cost 2.39% in the median paired total. Keeping this group and changing
the initial wide reservation from one row per eight positions to one
per four or sixteen cost 3.36% and 3.00% respectively. Omitting
`remember` from the forced group cost 2.36%. Marking `extra_index` cold
and keeping it out of line with the three forced calls cost 2.19%.

The fixed-rule trial with all eight calls inlined measured +0.19%
overall and −0.03% on pandas in this run. Keeping the eight calls and
marking `extra_index` cold and out of line measured −0.09% overall
(−1.28% to +0.73%) and −0.57% on pandas (−1.79% to +3.10%).
This last version kept the original decoder order, reserved one extra
row per eight positions and used no sharing. Its peak RSS medians fell
on all six corpora. The small time differences varied between runs.

### Stack check

The first candidate used the fixed-rule calls with cold allocation. It
kept the existing 14 rules and their indices.

On Spark `py-aebc56-memoselected` regenerated the translation and built
the read and write proofs. The generated functions took 273 seconds,
and the six affected memo modules took 2.1 to 3.3 seconds each.
`memo_put_frame` strengthens the write result by preserving the string
opener cache exactly, along with the tokens, arena and pattern flag.
`memo_put_stored` follows from this stronger result. The grammar uses
the same statement as before.

The untrained streaming executable was 739,736 bytes with SHA-256
`c03ae5e42926ec01ec1b5c50b60ab48134405f20156ced8c30ec3548ae4af588`.
The four-file DHAT workload used 9,352 allocations, 11,389,304 bytes
and 30,649,108 instructions.

The ordinary Rust suite passed, but the nested definition test overflowed
a 1 MiB thread with the unoptimized debug profile. The reference and
the first two-word trial passed the same test. In the disassembly on
Spark, `parse_expression` needed 448 bytes in the reference and 1,408
bytes with all eight calls forced inline. The eight-call trial passed
with optimization level one. The candidate must still fit with the
original profile. Leaving `remember` at ordinary `#[inline]` restored
the 1 MiB test without a depth or profile change.

### Three forced calls

The revised implementation forces inlining only for `memo_put`,
`left_recursive` and `grow`. It keeps `extra_index` cold and out of line.
The reservation is one wide row per eight significant positions. On
Spark, `py-aebc56-memolight` passed both workspace Clippy checks, ran
all 266 library tests on 1 MiB threads and repeated the differential
comparison without a difference. The 199 rule entries, all fixtures,
the 368 adversarial cases and the same six file sets were included
under the protocol above.

Aeneas took 57.5 seconds and Lake rebuilt the generated functions in
266 seconds. The six affected memo modules took 2.0 to 3.8 seconds
each. These figures exclude the rest of the grammar proofs.

The streaming executable was 739,736 bytes with SHA-256
`89a28ea89d107942867d21595c998f287d1bdbd45615155e25ed9b9e78bd3d23`.
The four-file streaming sample used 9,937,809 instructions. DHAT on
the four stages counted 9,352 allocations, 11,389,304 bytes and
30,625,162 instructions.

On Spark CPU 19, `py-aebc56-memofinal` ran ten streaming rounds in
path order with the untrained reference and three-call build. The time
change is the median of the ten paired changes. The other columns are
medians for each driver separately. RSS includes the process and input.

| Corpus | Reference ms | Trial ms | Change | Trial MB/s | Reference KiB | Trial KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CPython Lib | 208.43 | 209.92 | +0.48% | 176.24 | 15,564 | 14,540 |
| Django | 103.66 | 102.08 | −1.36% | 175.84 | 10,460 | 9,574 |
| pandas | 131.87 | 132.10 | +0.70% | 155.49 | 8,708 | 8,192 |
| SymPy | 190.55 | 185.82 | −2.64% | 141.95 | 23,422 | 22,072 |
| PyTorch | 435.44 | 440.37 | +1.22% | 171.51 | 31,680 | 28,724 |
| Home Assistant | 462.52 | 459.94 | −0.48% | 196.96 | 10,436 | 9,564 |

The six-corpus total changed by +0.21% (−0.81% to +6.60%), including
one 276.89 ms SymPy run. The same comparison over four rounds each in
reverse path, largest first, smallest first, alternating extremes and
shuffle order (seed 17) gave +0.53%, +0.63%, −2.64%, +0.11% and +0.17%.
Only smallest first improved in every round. The RSS decrease also
depends on order. For example, pandas in reverse order rose from 8,128
to 8,532 KiB. With the ABBA BAAB stage protocol, standard library parsing
on supplied tokens went from 109.05 to 112.19 ms and the whole pipeline
from 198.94 to 201.10 ms. The smaller table alone gave no reliable
speedup.

### Verification of the two-word implementation

[e0b47819](https://github.com/vtemian/seedbed/commit/e0b47819a88b937517435139fbab2d4659c5723e)
passed the full pre-commit hook in `py-aebc56-memocommit2` on Spark.
The first attempt found two missing dependencies in the specialized
grammar import list. After adding `MemoCode` and `MemoDirect`, all five
import tests and the full `make check` passed. CPython 3.14.10 matched
67 token fixtures and 1,915 trees. Both parsers rejected the same 74
token and 884 tree fixtures. The 9,816 Lake jobs included
`Proofs.Parser.Assembly`, `Proofs.Parser.File` and
`Proofs.CheckedFileTokenize`. The two-CPU hook took 1 h 20 min 55 s
with dependencies and the focused proofs cached.

The optional linked Rattle replay has a separate dependency on the
standard row fields and the standard logical model. The import test
only checks that each import has a corresponding source module.
The linked comparison needs a verified standard reference with its
original inventory as well as a check of the public statements against
the packed implementation. The native Rattle runtime and its benchmark
variants are unchanged.

### Sharing trials

The three-call implementation is the starting point for the sharing
trials. In a separate copy on Spark, `py-aebc56-memoortest` tested six
variants on 1 MiB stacks. All passed the 266 library tests.
`py-aebc56-memoorbench` rotated the reference, starting point and six
variants over eight path-order rounds with the same untrained profile
and CPU. The three-call implementation now measured −0.54% relative to
the reference (−1.09% to +0.51%). The sign varies across runs.

| Variant | Median paired change from reference | Range |
| --- | ---: | ---: |
| Rattle tag order for the second word | −0.80% | −1.37% to +0.05% |
| Use 30 bits for every second-word code | −0.66% | −1.08% to +0.29% |
| Also test for matches first | −0.39% | −1.06% to +0.61% |
| Also inline the index lookup and isolate promotion | −1.49% | −2.17% to −0.59% |
| Also reserve one row per sixteen positions | −0.96% | −1.31% to +4.16% |
| Keep the smaller reservation but isolate the wide write | +0.18% | −0.64% to +1.14% |

With 30-bit codes the tags in increasing order mean expression only,
both and bitwise OR only. Sharing requires equality of the whole code.
The best trial kept the one-in-eight reservation. Reducing the
reservation raised standard library peak RSS from 14,548 to 18,642 KiB
while reducing PyTorch peak RSS from 28,724 to 27,492 KiB. These
trials select a candidate for a separate proof and comparison.

### Verified sharing

[f44891c3](https://github.com/vtemian/seedbed/commit/f44891c30d03488872898055d42af4c8f068a3fa)
uses the one-in-eight reservation, tests for matches first and keeps
promotion out of line. The second word holds a pending bitwise OR answer
with tag 10 until an expression write can share it with tag 01. The
expression-only tag is 00. `write_direct_spec` proves that a successful
direct write has the effect of replacing just one logical slot. The
read and promotion proofs cover all tags. The write theorem also covers
the case where a shared answer must split.

On Spark, `py-aebc56-shareinit` passed 268 library tests on 1 MiB stacks,
including the last 30-bit match, different IDs, different ends and
overwriting one of two shared misses. Aeneas took 57 seconds and Lake
rebuilt the translated functions in 252 seconds. With imports cached,
the direct, read, promotion and write proof modules took 7.5, 4.9, 2.5
and 2.3 seconds respectively in `py-aebc56-shareproof1` through
`py-aebc56-shareproof3`. The full hook in `py-aebc56-sharecommit` took
1 h 26 min 19 s on two CPUs and finished 9,816 Lake jobs.

The same six-corpus shadow check agreed after all 41,647,199 writes.
Actual promotion counts matched the simulated sharing column above
in every corpus. The 1,228,624 wide rows bring initialized storage to
487,913,904 bytes. On the four-file DHAT workload the reservation still
cost 9,352 allocations and 11,389,304 bytes. DHAT recorded 31,036,477
instructions and Callgrind recorded 10,072,268 in the separate streaming
run. The streaming binary occupied 739,808 bytes with SHA-256
`f362f2db84e189e9579f7b202aafb450b821a342e0f45dc04a9767ce5d110de2`.
The differential check found no difference from `032e901c` over the
2,940 fixtures, 368 adversarial cases and six accepted file sets.

`py-aebc56-sharetimes` rotated all three untrained builds on Spark CPU 19.
The table gives median paired changes in total time for one pass over
the six corpora. Path order had 12 rounds and each other order had six.

| Order | From original | From eight-byte rows without sharing |
| --- | ---: | ---: |
| Path | −1.46% | −1.48% |
| Reverse path | −2.18% | −1.19% |
| Largest first | −0.71% | −1.38% |
| Smallest first | −4.99% | −2.25% |
| Alternating extremes | −1.52% | −1.35% |
| Shuffle, seed 17 | −1.45% | −1.31% |

Sharing reduced total time in all 42 rounds against both builds.
Path-order changes ranged from −2.98% to −0.54% against the original
and from −2.27% to −0.75% against the unshared version. In the separate
standard library stage driver, median whole time changed from 199.40
to 199.43 ms against the original.

## Integration at depth 1,200

[b6000b4d](https://github.com/vtemian/seedbed/commit/b6000b4de0aef8997a6b32e96c7763551d7b27b0)
incorporates [c55d3e27](https://github.com/vtemian/seedbed/commit/c55d3e2711b70cf04499215b8298cc98fb95eab6).
Upstream changed the parser depth and development profile, encoding
aliases, future names and Unicode escape checks. Both sides of the
following comparison include these changes. The independent Rattle
replay and native x86-64 timings remain open.

On Spark, `py-aebc56-main1merge` reran Charon and Aeneas, then passed
272 library tests on 1 MiB threads and seven proof import tests.
`py-aebc56-main1qual` repeated the differential comparison on 2,961
fixtures, all 199 rule entries for short fixtures, 368 adversarial cases,
the six accepted sets, all 1,873 standard library files and the rejected
Django file. All compared outputs agreed. Qualification reproduced
every inventory, refusal list and normalized token total above.

The ordinary release streaming binaries measured 1,003,104 bytes for
standard Rust and 1,002,448 for sharing. Their SHA-256 digests are
`5432325ef5cad056b9058af8628f1c0b3ea91e1015ef5f607cd13162729a1e9b`
and `9462db21a8be9807af9bf4dde88262c8912f29951058a240df595d091f1665af`.
The Ruff binary is unchanged. On the four-file DHAT workload both Rust
builds made 9,352 allocations. Allocated bytes fell from 12,562,052
to 11,389,304 and instructions rose from 30,565,072 to 31,050,313.
Streaming Callgrind instructions rose from 9,787,789 to 9,993,199.

`py-aebc56-main1times` used the same six orders, rounds, untrained
profile and CPU as the sharing comparison, with Ruff as the third
driver. Each fresh process read one file at a time outside the timer
and included destruction. Columns give path-order medians. Time change
compares paired Rust samples. Peak RSS includes input and process costs.

| Corpus | Standard ms | Sharing ms | Change | Sharing MB/s | Ruff ms | Standard KiB | Sharing KiB | Ruff KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CPython Lib | 208.14 | 206.51 | −0.71% | 179.15 | 256.01 | 15,948 | 14,932 | 8,092 |
| Django | 101.74 | 99.78 | −1.98% | 179.88 | 119.53 | 10,652 | 9,768 | 5,942 |
| pandas | 129.80 | 129.89 | +0.06% | 158.14 | 158.59 | 8,708 | 8,194 | 5,022 |
| SymPy | 184.77 | 178.94 | −3.06% | 147.41 | 236.18 | 23,804 | 21,884 | 11,742 |
| PyTorch | 431.53 | 430.25 | −0.41% | 175.54 | 522.47 | 31,872 | 28,916 | 13,782 |
| Home Assistant | 453.87 | 452.84 | −0.25% | 200.05 | 588.87 | 10,476 | 9,808 | 5,254 |

Path-order total times ranged from 1,501.11 to 1,516.82 ms for standard
Rust, 1,490.06 to 1,509.07 ms with sharing and 1,877.11 to 1,895.54 ms
for Ruff. Median paired Rust time changed by −0.93% (−1.45% to +0.18%).
Reverse path, largest first, smallest first, alternating extremes and
shuffle gave −0.63%, −0.36%, −3.52%, −0.33% and −0.38%. In the stage
driver, standard library parsing on supplied tokens went from 112.56
to 110.49 ms and whole time from 200.93 to 200.45 ms. These measurements
show lower path-order RSS and a small overall time change. The 20%
time target remains open.

The two-CPU hook `py-aebc56-main1commit` passed in 1 h 24 min 33 s
with a warm build directory. CPython 3.14.10 matched 71 token fixtures
and 1,922 trees. Both parsers rejected 74 token and 894 tree fixtures.
The final Lake build completed 9,923 jobs including 385 seconds for
`SeedbedPython.Funs` and 13 seconds for `Proofs.Parser.Assembly`.

## Reading Python tokens

[b8f96399](https://github.com/vtemian/seedbed/commit/b8f96399b3fc27e7684a990252ef093736c73a3a)
routes span reads through `token_at`. Its theorem gives the exact
token at every in-bounds position. [d80ce6ef](https://github.com/vtemian/seedbed/commit/d80ce6ef917f937d2dd090c61ea6a85ef2c0dc17)
shares `at_discriminant_spec` and `at_kind_spec` across the grammar proofs.
The physical significant-token vector is still full width.

On Spark, `py-aebc56-readqual` compared with `c55d3e27` on 2,961
fixtures, all 199 rule entries for fixtures up to 4,096 bytes, 368
adversarial inputs and the six accepted sets. Another 6,030 cases
changed a single caller-supplied token span or all spans in one of 21
streams. Ten ranges covered reversed endpoints, the 32-bit boundary,
larger offsets and `usize::MAX`. The inputs included interpolated strings
with 64 fields and a final format specifier. The probe compared the
raw parse, the checks on a successful tree, the checked parse and,
below 40 tokens, all rule entries. Every compared result agreed.

The four-file DHAT run reported 9,352 allocations, 11,389,304 bytes
and 31,050,262 instructions. The streaming Callgrind run reported
9,990,843 instructions. Spark jobs `py-aebc56-readcommit` and
`py-aebc56-kindcommit` passed the full hooks in 1 h 28 min 20 s
and 1 h 13 min 36 s respectively, including a focused proof build
in the second job.

### Significant-token trials

These are isolated Rust trials from `b8f96399`. They replace the
parser's copy of significant tokens. The lexer still produces a full
vector. All comparisons use untrained release builds on Spark CPU 19,
the same accepted files, path order, one warmup, rotating process order
and destruction inside the timer. The percentages compare summed times
per round against the full-width accessor in the same run.

| Spark job | Rounds | Best trial | Median change | Range |
| --- | ---: | --- | ---: | ---: |
| `py-aebc56-tokpilotbench` | 10 | 12-byte rows and a separate loop for the wide suffix | +2.75% | +2.17% to +3.29% |
| `py-aebc56-tokcoldbench` | 11 | Same 12-byte trial after varying cold paths and layout | +2.87% | +2.71% to +3.38% |
| `py-aebc56-tokthinbench` | 14 | Eight-byte rows with a 32-bit start and 16-bit length | +2.27% | +0.67% to +5.95% |

The two best layouts keep a kind in every row, including those with
a separate range. Reading a range checks the distance from the end
against the length of the wide suffix. The eight-byte version uses a
wide range for a reversed span, a large start or a long token. Separating
the kind and range into two vectors also increased time. The eight-byte
trial lowered median peak RSS in all six sets, including 28,976 to
26,516 KiB for PyTorch. The 12-byte trial raised PyTorch RSS to
31,238 KiB in the same run.

In the second comparison, separate loops over 6,073,369 significant
standard library positions measured filtering, reading both endpoints
and reading the kind. Each process repeated each loop five times.
The median per pass went from 5.151 to 5.739 ms for filtering, from
3.566 to 3.882 ms for endpoints and from 3.098 to 3.077 ms for kinds.
All checksums agreed. The production parser retained its verified path.

### A compact buffer for supplied tokens

[beef1d2f](https://github.com/vtemian/seedbed/commit/beef1d2fa994e662667bf4593725e10453366356)
adds `PackedTokens::from_tokens` and indexed access by value. A row
contains the kind and two independent 32-bit endpoints. At the first
endpoint that does not fit, the buffer stores that token and the
remaining suffix at full width. It reserves row capacity for the input
length, so an early exception can retain unused capacity. There is no
new source size limit. Trivia and zero-width tokens survive.

The Lean model concatenates the decoded prefix and the full suffix.
`push_spec` preserves the old sequence, appends the exact token and
maintains the invariant that any nonempty suffix starts with an
exceptional span. `all_narrow` proves that every token occupies a
compact row when all endpoints fit. `round_trip` gives the original
length and exact optional lookup for every supplied slice and index.
The 12-byte size is a Rust layout test on ARM64.

`py-aebc56-packrename` passed 275 library tests with 1 MiB test stacks.
Aeneas took 57 s and Lake built the translated functions in 318 s.
`py-aebc56-packproof` rebuilt the storage proofs in 2.9 s with imports
cached. Across 26,734 files and 267,981,606 bytes it compared the kind
and both byte offsets of all 47,649,545 tokens, the length, emptiness
and the first out-of-bounds read. All matched. The full Spark hook
`py-aebc56-packcommit` passed in 1 h 24 min 31 s with 9,925 Lake jobs.
CPython 3.14.10 fixture counts matched the depth-1,200 run above.

`py-aebc56-packtimes` used the same six accepted sets, warmup and
rotation on CPU 19, with nine rounds. The snapshot driver used
`rustc -O -C codegen-units=1 -C lto=fat` and the streaming timer.
It called `tokenize`, optionally constructed a second buffer, dropped
the original if copied, then passed the retained buffer through
`black_box` and dropped it. There was no parser or training in this test.

| Retained tokens | Total time, min / median / max ms | Paired median from original | PyTorch peak KiB |
| --- | ---: | ---: | ---: |
| Original vector | 542.83 / 543.27 / 544.95 | — | 8,512 |
| Full-width copy | 568.58 / 570.23 / 574.50 | +4.94% | 13,776 |
| Packed copy | 678.90 / 687.12 / 691.53 | +26.48% | 11,016 |

The packed copy used less peak memory than the full-width copy on
every corpus. Its extra pass increased time by 24.97% to 27.20%
against the original vector. Keep this operation optional and measure
direct emission separately.

The ordinary whole-parser driver still uses the original vector.
At both `b8f96399` and `beef1d2f` its 1,002,232-byte executable had SHA-256
`fb3f4f5af1555131277b824bcd9f13a20c60ae266375f06aabcd3e03e40cf95e`.
The paired difference between these identical executables ranged from
−0.43% to +0.63%. The median change from `c55d3e27` to `beef1d2f` was
−0.42% (−1.52% to +0.07%). The 20% target remains open.

### Direct lexer emission trials

`py-aebc56-emitpilot` built isolated variants of `beef1d2f` on Spark.
The same lexer wrote to the full-width vector or the compact buffer.
It reserved the original token capacity in just the selected vector.
The runtime variants tested the output mode first, checked for an
empty wide suffix first, or switched a flag on the first exception.
The compile-time variant used a Boolean constant parameter on the
lexer. Each ran with and without forced inlining of the two packing
helpers. All eight variants passed the 275 tests on 1 MiB stacks and
matched the kind and both endpoints between output modes for all
47,649,545 tokens. These trials have no separate Lean verification.

`py-aebc56-emittimes` used the same compiler flags and six sets as the
snapshot driver, with a warmup and a full rotation on CPU 19. For
lexing alone it timed retaining and dropping the selected buffer.
The whole driver called the original full-width API and `parse_checked`
then dropped the tokens and tree. This tests the effect on existing
callers. The packed result has yet to reach the parser in these trials.

The original whole driver ranged from 1,529 to 1,902 ms. To check this
variability, `py-aebc56-emitconfirm` repeated the original, the trial
that tested the mode first and both compile-time variants for two
rotations. The packed output comparison included the original copy
and used the full-width lexer as the reference. This gave ten rounds
for packed output and eight for the existing API. The table shows
median paired changes
and their ranges for compile-time selection without forced inlining.

| Scope | First run | Repeat |
| --- | ---: | ---: |
| Full-width lexing | −0.18% (−6.96% to +15.87%) | +1.15% (−9.23% to +15.60%) |
| Packed lexing | −0.85% (−9.13% to +7.59%) | −4.20% (−13.52% to +2.71%) |
| Existing checked parser, including lexing | +0.12% (−4.54% to +5.97%) | −1.01% (−6.39% to +0.85%) |

These runs do not establish a time improvement. In the repeat,
median peak RSS for full-width versus direct packed lexing fell
from 5,724 to 3,976 KiB on CPython, 3,660 to 2,976 on Django,
3,944 to 2,934 on pandas, 7,104 to 4,644 on SymPy, 8,512 to 5,496
on PyTorch and 4,264 to 3,204 on Home Assistant. The whole parser
with runtime mode selection took 2.51% and 2.80% longer at the
median. This led to the compile-time implementation below.

### Direct emission with the translated lexer

[50631d7b](https://github.com/vtemian/seedbed/commit/50631d7b95aaee52d757181cc393341ac47ef33a)
adds `into_tokens`. Its loop reconstructs the original sequence from
the compact prefix and wide suffix. If the prefix is empty it returns
the existing vector. For an arbitrary supplied slice, `restored_calls`
proves equality of `parse`, `parse_rule`, `check` and `parse_checked`
before and after the round trip, including failures.
[62c0c060](https://github.com/vtemian/seedbed/commit/62c0c06033764db5d2d4cdb3565fffd873bf5677)
adds full-width writes to the same buffer. `push_value` gives the same
logical append in either mode.

[ece41c4a](https://github.com/vtemian/seedbed/commit/ece41c4a9bc77fb461726c4f8147f757ec4a4089)
selects the output mode at compile time. Both entry points check the
text before scanning. The full-width API still returns a vector without
copying it. The packed API allocates the wide suffix only if needed.
`scan_correct` proves both specializations against the independent
lexical model. `tokenize_packed_eq` proves that expanding a successful
packed result or passing through its error gives exactly `tokenize`.
This uses the existing bound `2 * source.length + 2 ≤ Usize.max`.
There is no new file size check.

Spark jobs `py-aebc56-unproof2`, `py-aebc56-bufproof2` and
`py-aebc56-lexprepare4` compared raw results against `c55d3e27` on
2,961 fixtures, 6,030 supplied-span cases, 368 adversarial inputs and
the six accepted sets. All matched. The last job compared the two
lexer outputs on 26,734 files totaling 267,981,606 bytes and 47,649,545
tokens. It passed 277 library tests on 1 MiB stacks. Aeneas took 61 s,
the translated functions took 341 s to build, `Proofs.Tokenize` took 24 s
and `Proofs.Lexical.LineLoop` took 4.1 s. The full hooks used two CPUs
and existing caches. All three passed 9,925 Lake jobs, 71 matching and
74 rejected token fixtures, and 1,922 matching and 894 rejected tree
fixtures with CPython 3.14.10.

| Spark hook | Wall time |
| --- | ---: |
| `py-aebc56-uncommit` | 2 h 37 min 22 s |
| `py-aebc56-bufcommit` | 2 h 23 min 52 s |
| `py-aebc56-lexcommit` | 1 h 25 min 22 s |

The first implementation increased whole-parser time by 1.44% in
the snapshot driver and 0.65% in Cargo (`py-aebc56-lextiming`).
Changing field order or inlining just the API wrappers still cost
at least 0.76% at the median across four corpora (`py-aebc56-lexmatrix`).
Inlining the wrappers, name scanner and operator dispatch reduced the four-file
Callgrind count from 9,990,869 to 9,620,484 (`py-aebc56-lexemit`).
Whole-parser timings varied from −12.65% to +24.94% in the exploratory
run (`py-aebc56-lexemittime`).

`py-aebc56-lex4timing` repeated the comparison over all six accepted
sets on Spark CPU 19. Each scope used one warmup, 12 rounds in path
order, rotating fresh processes, no training and destruction inside
the timer. The snapshot build used the same flags as the copy trial.
The control added the same inlining hints to `62c0c060`. Each paired
change compares the sum of all six times in a round to `62c0c060`
without hints, using the original full-width output as the reference.

| Scope and output | Total min / median / max ms | Paired median | Paired range |
| --- | ---: | ---: | ---: |
| Lexer, control | 528.06 / 531.15 / 533.47 | −2.45% | −2.99% to −1.99% |
| Lexer, full width | 529.38 / 531.57 / 537.49 | −2.33% | −2.89% to −1.27% |
| Lexer, packed | 528.16 / 529.17 / 529.59 | −2.80% | −3.05% to −2.42% |
| Snapshot checked parser, control | 1,495.40 / 1,505.51 / 1,516.84 | +0.22% | −0.91% to +1.49% |
| Snapshot checked parser, full width | 1,488.55 / 1,494.73 / 1,507.11 | −0.52% | −2.13% to +0.16% |
| Cargo checked parser, full width | 1,482.33 / 1,487.74 / 1,492.86 | −1.46% | −1.95% to −1.01% |

Against the control, packed lexing changed time by −0.37% (−0.75%
to +0.07%). Most of the time saving came from inlining. The peak RSS
saving applies to lexing alone. Both whole-parser drivers still call
`tokenize` and `parse_checked`. The table gives median peak KiB by
scope and throughput for the new executables in decimal MB/s.

| Corpus | Lexer original | Lexer packed | Packed MB/s | Cargo upstream | Cargo candidate | Cargo MB/s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CPython Lib | 5,724 | 3,976 | 507.26 | 15,948 | 14,930 | 179.53 |
| Django | 3,660 | 2,976 | 506.89 | 10,652 | 9,764 | 180.81 |
| pandas | 3,944 | 2,936 | 470.58 | 8,708 | 8,256 | 159.19 |
| SymPy | 7,104 | 4,644 | 439.56 | 23,804 | 21,880 | 145.72 |
| PyTorch | 8,512 | 5,496 | 508.47 | 31,872 | 28,974 | 177.61 |
| Home Assistant | 4,264 | 3,204 | 537.83 | 10,436 | 10,004 | 202.22 |

The ordinary Cargo release grew from 1,002,232 to 1,003,368 bytes
with SHA-256 `14cda03c6598d993e8a28909872f74c3c1205351a6fe22536b443764fe213f56`.
Against upstream `c55d3e27` the paired total fell 2.33% (1.68% to 3.27%).
This includes the earlier memo changes. The 20% target remains open.

## Checked parsing from packed tokens

The public call sequence at `4a98c9f0` is

```rust
let tokens = seedbed_python::tokenize_packed(source).ok()?;
let count = tokens.len();
let tree = seedbed_python::parse_checked_packed(source, tokens).ok()?;
drop(std::hint::black_box(tree));
Some(count)
```

This is the body of the timed callback in the project driver. It consumes
the tokens. The count includes trivia. The parser still sees full-width
significant tokens. It returns their allocation for the checks after a
match, so token checks cannot take precedence over a parse failure.
Existing callers that retain tokens or borrow nodes keep their APIs.

### Proof boundaries

* `993d6d92` proves that removing comments, nonlogical newlines and a
  byte order mark preserves the exact parse, rule, check and checked
  parse results for arbitrary supplied slices. The check proof covers
  both the streaming test and the ordered retry, including error offsets.
* `2d3b6e7d` proves that filtering the short rows then the wide suffix
  gives that same list. The initial reserve of at most 65,536 tokens
  can grow freely.
* `e928ab52` proves that successful file parsing returns the same
  sequence. A Rust test checks pointer identity on both pattern paths.
* `4a98c9f0` proves equality of checked results for a packed buffer and
  its logical tokens, including buffers made by `from_tokens`. The
  existing assumptions are `U32.max < Usize.max` and
  `tokens.length + 2 ≤ Usize.max`. For the composed lexer and parser
  the length assumption is `2 * source.length + 4 ≤ Usize.max`.
  [CheckedPacked.lean](../lean/Proofs/CheckedPacked.lean) preserves
  lexical failures, parse errors and every field of a successful tree.
  It also transfers `CheckedAgrees` to the new API.

These equalities compare two paths in the current translation. Agreement
with the earlier Rust executable was tested separately. Spark job
`py-aebc56-pcproof4` compared both paths with `c55d3e27` using full
debug dumps of the tokens, raw trees, checked trees and errors. It
covered 2,961 fixtures, 6,460 supplied-span cases, 368 adversarial
cases and the 26,734 accepted files. All agreed. The harness also ran
all 199 rule entries for fixtures up to 4,096 bytes and supplied streams
under 40 tokens before adding trivia. The new tests exercise a depth
failure after a mixed string, missing EOF and an error at `usize::MAX`.
All 282 library tests passed with a 1 MiB test-thread stack.

### Selecting the filter

Spark jobs `py-aebc56-sigpilot` and `py-aebc56-sigtime` tested private
prototypes based on `993d6d92`. They used Rust optimization level 3,
one code generation unit, fat LTO, no training and the streaming driver
on CPU 19. All agreed on the aggregate file, byte and token counts.
Over ten rotating rounds in path order, the original median was
1,506.92 ms. Per-token lookup added 8.11% at the paired median.
Separate loops with a full reserve added 1.13%. Limiting only the
initial reserve changed time by −0.26% (−0.40% to −0.06%).

Dropping trivia while lexing and counting it separately changed time
by −3.20% (−3.53% to −2.57%). This prototype still needs proofs for
the discarded count and gaps in the token stream. It remains outside
the library. The verified filter keeps the original unfiltered stream
available until the caller consumes it.

### Matched release measurements

`py-aebc56-pctiming` used CPU 19 on ARM64 Spark, ordinary Cargo release
builds of the project driver, no training, one warmup, eight rounds
per order and rotating fresh processes. All builds accepted 267,981,606
bytes and counted 47,649,545 tokens. Timings include destruction. The
ordinary callback in the temporary comparison manifest produced a
byte-identical executable to the repository's `rust` target. The machine
was busy even with exclusive access to the Seedbed queue. The one-minute
load at admission was 22.73. Compare paired runs within this job.

| Order | Packed min / median / max ms | Paired vs ordinary at `4a98c9f0` | Paired vs upstream `c55d3e27` |
| --- | ---: | ---: | ---: |
| Path | 2,046.67 / 2,072.79 / 2,169.04 | −2.85% (−5.73% to +1.80%) | −7.94% (−9.63% to −4.91%) |
| Reverse | 2,015.90 / 2,052.99 / 2,132.22 | −1.25% (−2.38% to +5.15%) | −6.09% (−7.82% to −3.28%) |

Each comparison uses the median and range of the percentage change
in the sum of all six times per round. Packed results were slower in
some rounds against the ordinary API, including a slower corpus median
for SymPy in reverse order. The table gives median peak process KiB in
path / reverse order and packed throughput in decimal MB/s.

| Corpus | Upstream KiB | Ordinary KiB | Packed KiB | Packed MB/s |
| --- | ---: | ---: | ---: | ---: |
| CPython Lib | 15,948 / 14,864 | 14,964 / 13,186 | 13,964 / 11,852 | 126.98 / 129.28 |
| Django | 10,652 / 12,398 | 9,756 / 11,700 | 8,572 / 10,660 | 133.02 / 128.21 |
| pandas | 8,704 / 8,128 | 7,992 / 8,688 | 6,996 / 7,760 | 128.17 / 118.82 |
| SymPy | 23,802 / 24,730 | 22,352 / 22,512 | 20,924 / 20,268 | 95.42 / 94.33 |
| PyTorch | 31,872 / 27,988 | 28,852 / 26,404 | 25,832 / 21,772 | 105.55 / 116.27 |
| Home Assistant | 10,436 / 9,140 | 9,996 / 8,582 | 8,904 / 7,224 | 175.03 / 173.48 |

On the four-file DHAT sample all three executables allocated 3,138
blocks. The packed executable traded extra instructions for less heap
traffic. The figures include the streaming driver.

| Build | Allocated bytes | Peak live bytes | Callgrind instructions | Executable bytes |
| --- | ---: | ---: | ---: | ---: |
| Upstream | 4,090,005 | 1,964,815 | 9,787,741 | 1,003,104 |
| Ordinary | 3,699,089 | 1,770,531 | 9,620,135 | 1,003,368 |
| Packed | 3,359,429 | 1,452,411 | 9,760,237 | 1,003,288 |

SHA-256 for the ordinary build was
`60f7f1da4dff8ec51c5b5ff3176f38e8cb989e278b7bcab56e6dc58dde6dfd62`
and for the packed build
`6499573264748011b4f3af081892395a8d153a21ed80c8934aed89530ea54f55`.

The full Spark hooks repeated the CPython 3.14.10 fixture comparisons
with the same counts as the lexer work above. Wall time excludes the
queue and includes unrelated language checks with warm caches.

| Spark hook | Wall time | Lake jobs |
| --- | ---: | ---: |
| `py-aebc56-trivcommit` | 31 min 08 s | 9,927 |
| `py-aebc56-sigcommit` | 1 h 16 min 38 s | 9,929 |
| `py-aebc56-owncommit` | 1 h 04 min 01 s | 9,929 |
| `py-aebc56-pccommit` | 1 h 04 min 49 s | 9,931 |

The last Python translation took 151.45 s. Its generated functions took
517 s to compile. The new checked equality module took 2.8 s with its
imports built. The 20% goal, retained storage across files, compact
nodes, additional fast paths and the final matched matrix remain open.

## Optional Rattle replay

The existing Rattle implementation uses the original memo and lexer
fields. At `88ae7d2c`, [port_reference.py](../tools/port_reference.py)
selects the matching Python library sources, generated model, Python
proofs and grammar adapter at `c55d3e27`. A private Git index supplies
the current specification, grammar, Rattle and remaining tools. The
optional `verify` target replays the original comparison there. It also
requires a full packed Rust proof export and compares the required
Lean and AnTT statements across Rust models. Neither Rust build links
Rattle.

Spark job `py-aebc56-main3merge` ran 40 harness tests in each tree.
All shared proof input hashes and the owners of the 267 required
statements agreed between the inventories of 6,595 packed and 6,511
standard declarations. Tests cover stale sources, incomplete checks
and changed statements. The native x86-64 replay and matched Rattle
benchmarks remain open. No safe Bastion slot was available.

## Ordinary API under profile training

The [first x86-64 guardrail run](https://github.com/vtemian/seedbed/actions/runs/53083820082/job/164379479955)
at `1851a898` failed. All 14 candidate times exceeded the slowest
reference time. Median end-to-end time rose from 315.62 to 328.00 ms
(+3.92%). Parsing rose 6.09% and tokenization rose 2.63%. The two
executables accepted the same 1,866 files, 37,049,947 bytes and
6,501,521 tokens. CI trains on each checkout's own `tools/*.py`.

To separate training inputs from code changes, Spark jobs
`py-aebc56-pgopilot`, `py-aebc56-pgoalt` and `py-aebc56-pgohints`
built the `bench` example with Rust 1.96.0 using the training and
profile merge steps in [build.py](../tools/pgo/build.py). All trained
on the same sorted 91 top-level Python tools at `1851a898` (1,694,510
bytes and 296,696 tokens). The SHA-256 of the `sha256sum tools/*.py`
manifest was `fcdb3744d654cb617b654bcfa509e8903a1ddf502baa3782d4786a4430d7fdeb`.
The upstream library at `1a38d7e3` matched `c55d3e27` byte for byte.

The Spark timings below cover the ordinary `tokenize` and
`parse_checked` calls through destruction. The CPython 3.14.10 list
contained 1,866 files, 36,995,931 bytes and 6,495,459 tokens. Each
variant used CPU 19, one warmup, rotating fresh processes and one
repetition per process. Compare only within each run.

In ten rounds of `py-aebc56-pgostages2`, the paired median rose 3.96%
at `1851a898`. Reverting the memo layout alone in a private trial
still added 4.39% over upstream. Letting LLVM choose when to inline
`left_recursive` and `grow` reduced the gap to 0.58%. The one-minute
load at admission was 3.10.

In `py-aebc56-pgohinttime`, eight rounds per profile tested the same
change alone and together with keeping `scan` out of line. The one-minute
load was 14.05 at admission. Times are medians in ms. Percentages give
paired medians and ranges against the corresponding upstream build.

| Library | Trained ms | Trained change | Untrained ms | Untrained change |
| --- | ---: | ---: | ---: | ---: |
| Upstream | 182.67 | — | 240.90 | — |
| `1851a898` | 191.05 | +5.93% (+1.87% to +8.73%) | 241.31 | +0.47% (−4.79% to +3.00%) |
| Relax parser hints | 185.69 | +3.30% (−6.52% to +5.94%) | 245.81 | +1.74% (−1.79% to +8.24%) |
| Also separate `scan` (`52af864e`) | 182.72 | +1.56% (−5.86% to +9.77%) | 237.06 | −1.43% (−16.57% to +2.05%) |

Compared directly with `1851a898`, the combined change reduced median
paired time by 2.82% trained and 3.00% untrained. Both ranges crossed
zero. The trained parser stage fell from 104.22 to 95.48 ms. The
four-file DHAT sample with startup subtracted gave 9,352 allocations
for every build.

| Trained library | Allocated bytes | Instructions | Executable bytes |
| --- | ---: | ---: | ---: |
| Upstream | 12,562,052 | 22,852,949 | 1,066,744 |
| `1851a898` | 11,389,304 | 24,466,910 | 1,065,632 |
| `52af864e` | 11,389,304 | 23,420,553 | 1,066,808 |

Spark job `py-aebc56-hintprep` reproduced the untrained trial binary
byte for byte. It repeated the raw comparison above on all fixtures,
span variations, adversarial cases and six corpora with no differences.
All 282 library tests passed with a 1 MiB stack. The fresh translation
changed only source locations. The full hooks `py-aebc56-replaycommit`,
`py-aebc56-main3commit` and `py-aebc56-hintcommit` passed in 44 min 07 s,
2 h 02 min 48 s and 2 h 59 min 17 s respectively. The last build ran
10,209 Lake jobs, including 482 s for `SeedbedPython.Funs`.

The [next x86-64 comparison](https://github.com/vtemian/seedbed/actions/runs/53170850203/job/164652402066)
tested `52af864e` with `ce34f095` against that base on the same runner.
Both checks passed. The ordinary API still had a slower median, 294.46
versus 286.64 ms (+2.73%). Tokenization rose 6.43%, parsing rose 2.28%
and the checks fell 2.21%. DHAT measured 11,389,304 versus 12,562,052
allocated bytes (−9.34%), 9,352 blocks for each and 5.34% more
instructions. The timing ranges overlapped. This leaves an ordinary
API performance risk to check on the next integration candidate.

## Common punctuation

At [093241fb](https://github.com/vtemian/seedbed/commit/093241fbf7ab0e8612d066a71c1b54b033cb66c9),
`lex_token` handles commas, parentheses, square brackets, colons and
equals signs directly. A comma needs no lookahead. An equals sign needs
one more byte. The bracket and colon cases reuse the existing routines
for nesting and interpolation.

In [Dispatch.lean](../lean/Proofs/Dispatch.lean), `lex_token_step` relates
the translated function to the dispatch used in the lexical proofs.
`dispatchOperator_eq` proves that omitting the extra reads preserves the
entire result and lexer state, including errors, in both storage modes.
It uses the original bounds on the current byte and room for two bytes
of lookahead arithmetic. The byte reads themselves can pass EOF.

The new tests compare the two dispatch paths on 3,591 inputs covering
each initial byte alone, followed by any byte, and with a further `=`.
They also check nested template fields, a mismatched closer after a
multibyte name and the byte ranges of `λ,===`. On Spark all 284 library
tests passed with a 1 MiB test-thread stack. The raw comparison against
`c55d3e27` again matched on 2,961 fixtures, 6,460 supplied-span cases,
368 adversarial cases and 26,734 files across the six corpora.

The translation in `py-aebc56-puncprep2` took 61.21 s in Aeneas and
compiling `SeedbedPython.Funs` took 320 s. The final dispatch proof
built in 7.4 s in `py-aebc56-puncproof9`. The full pre-commit hook in
`py-aebc56-punccommit` passed in 1 h 12 min 13 s with 10,209 Lake jobs.

### Choosing the lexer change

Spark jobs `py-aebc56-lexfocus` and `py-aebc56-lexfocustime` compared
19 private variants with `2eb11ca4` and upstream `ce34f095`. They used
the ordinary API, the same 91 training files and CPython 3.14.10 list
as above. The upstream Python library still matched `c55d3e27`. Both
profiles ran on CPU 19 with one warmup, seven timed rounds, one
repetition per process and a rotation of three positions per round.
One-minute load was 10.87 at admission to the exclusive Seedbed queue.

Times are median ms through destruction. Changes are the median and
range of paired percentages in each profile.

| Profile | Upstream | `2eb11ca4` | Direct punctuation | Change vs upstream | Change vs `2eb11ca4` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trained | 212.34 | 213.75 | 209.75 | −1.82% (−8.89% to +10.44%) | −3.92% (−8.51% to +2.09%) |
| Untrained | 275.23 | 278.27 | 276.61 | +0.45% (−6.85% to +6.72%) | −1.21% (−3.44% to +10.24%) |

Compared with `2eb11ca4`, the lexer alone changed by −5.73% trained
(−9.51% to +1.46%) and −4.44% untrained (−13.65% to −0.52%).
The ranges for total time crossed zero in every comparison. The
trained four-file DHAT sample still allocated 11,389,304 bytes in
9,352 blocks. Instructions fell from 23,420,553 to 22,794,269 and
executable size rose from 1,066,808 to 1,066,880 bytes. The untrained
binary built from the reviewed change matched the trial byte for byte
at SHA-256 `8d71c72d246d3f18bad67be7d917f317352d36d05596cd3de787ed3dbcfd0f57`.

The name scanner trials did not show a consistent benefit. A table
that counted the initial run of ASCII continuation bytes in a group
of four or eight raised trained median paired lexer time by 6.55%
and 4.07% respectively against `2eb11ca4`. Testing all characters in
groups of two or four added 0.36% and 3.78%. Classifying eight bytes
in a single word added 1.49% trained and saved 0.27% untrained.
These trials only checked aggregate workload counts. They remain
outside the library. Other opportunities include comments and spaces.

The [x86-64 comparison at 093241fb](https://github.com/vtemian/seedbed/actions/runs/53256173455/job/164924466427)
against `5905ee0f` failed. All 14 end-to-end times were slower than
the slowest baseline time. The median rose from 246.19 to 249.15 ms
(+1.20%). Tokenization rose 1.71%, parsing rose 0.81% and checks fell
1.67%. Both builds accepted 1,866 files, 37,049,947 bytes and 6,501,521
tokens. DHAT recorded 9.34% fewer allocated bytes, equal allocation
counts and 2.27% more instructions. The ordinary API still needs work.
