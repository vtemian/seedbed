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

The current parser copies significant tokens into a second vector, reserves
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
| Memo | Eight bytes per common row, lossless promotion and sharing | Original layout | Logical reads and writes, single-entry encoding model | Lean boundary examples, Rust packing open |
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
that a future compact entry can store a relative length. The original
layout ignores this argument and keeps the absolute end.

`memo_get_exact` still characterizes reads at any position, including
out-of-bounds reads, without assuming valid storage. On a valid table
`extra_index_spec` proves that allocating an extra row preserves all
logical entries. `memo_put_stored` changes only the requested position
and rule. These results cover the original 20-byte rows. Packing also
requires proving that promotion copies the existing entries exactly.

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
These are Lean model results. The Rust bridge and promotion proof remain
open.
