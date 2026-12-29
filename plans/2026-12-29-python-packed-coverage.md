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
| Number boundaries | Same end or lexical error for every suffix | Open | Open | Open |
| Memo | Eight bytes per common row, lossless promotion and sharing | Open | Open | Open |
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
