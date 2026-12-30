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
| Token storage | Twelve bytes per common token, exact filter and wide spans | Open | Open | Open |
| Tree storage | Thirty-two bytes per common node, stable IDs and side tables | Open | Open | Open |
| Reuse | Same outcome from fresh or previously used storage | Open | Open | Open |
| Scanner | Exact token sequence, offsets and first error | Open | Open | Open |
| Expressions and calls | Same precedence, probes, state and depth behavior | Open | Open | Open |
| Statements and assignments | Same alternatives and resource failures | Open | Open | Open |
| Check filtering | Same first failure, including offset | Open | Open | Open |
| Public composition | Full decoded results, errors and downstream access | Open | Open | Open |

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
