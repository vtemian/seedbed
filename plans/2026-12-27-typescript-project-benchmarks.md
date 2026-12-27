# TypeScript project benchmarks

A profile-guided build and a streaming corpus driver reduced the sum of median CPU times
from 36.03 s to 25.17 s across four projects. The full parser and all 352 syntax checks
are the same Rust code as in [the baseline](https://github.com/vtemian/seedbed/commit/0b04ca21099c5844d86560d714886e1b088a6fed).
The Lean specification and the proofs are unchanged. Timings cover the native
`ts_corpus` executable. Other programs linking the library can get different results.

## Full corpus

Each row compares the ordinary release at the baseline with the profile-guided release
using the streaming driver. Values are medians of three fresh processes per build,
alternating which ran first. CPU includes user and system time. Wall time includes
reading files and writing verdicts. RSS is the process high-water mark in MiB.

| Project | Files | CPU seconds | Wall seconds | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| TypeScript | 709 | 4.64 → 3.13 | 4.66 → 3.13 | 179.9 → 163.6 |
| VS Code | 4,624 | 16.80 → 11.85 | 17.10 → 11.95 | 86.3 → 38.1 |
| Angular | 3,532 | 6.91 → 4.71 | 7.50 → 5.02 | 56.4 → 34.6 |
| Grafana | 5,237 | 7.68 → 5.48 | 8.42 → 6.05 | 38.6 → 17.1 |

All 14,102 files (126,610,143 bytes, including 2,850 TSX files) parsed in both builds
and had no compiler parse diagnostic. Seedbed accepted 12,458 after checks. Both builds
reported the same first check, priority and byte range for each of the other 1,644.
Of these, 1,634 hit decorator placement under the standard decorator rules, eight hit
module keyword placement and two hit the ambient module export check. These are
syntactic checks under Seedbed's profile. The comparison does not resolve project
compiler options, types or symbols.

I also compared the two Rust builds on 23,388 inputs from the pinned TypeScript
repository's `tests/cases`. Both returned 21,408 successes, 1,213 check violations and
767 syntax failures. Every verdict field matched, including byte offsets where
available. This comparison checks the effect of optimization. It does not measure
agreement with the compiler on erroneous programs.

For that separate comparison, split UTF-8 test cases at `// @filename:` directives,
keep each virtual file's original basename and preserve its text. For cases without
directives use the whole input. Apply the same four file extensions as in the
project runs. Seven source files had invalid UTF-8 and 3,475 virtual files had
other extensions.

The driver reads, checks and drops each file before reading the next in verdict mode.
A control run with streaming alone peaked at 162.5, 36.8, 33.3 and 15.9 MiB in table
order. It took 35.90 CPU seconds. Streaming explains the memory reduction and profile
guidance explains most of the speedup.

A single large file still needs its whole arena. On just
the twelve largest accepted files per project, the optimized driver used 1.6 MiB
more peak RSS on VS Code and 0.6 MiB more on Grafana in a single run. The profile
also increased the executable from 1.33 MB to 2.87 MB. A smaller speculative cache,
forced inlining and changes to the node layout were tried separately. They are
excluded from the reported build. Boxing the method body reduced the node size but
would change a public enum payload.

## Parse and check time on accepted files

For each project the two Rust builds processed the same accepted files in the same
order. Each column gives median milliseconds over three repetitions with inputs
in memory. The checks column starts after parsing. The combined column times a
separate call to `full::checked::read`. The last column times the compiler's
`createSourceFile` with JSDoc parsing disabled, after a warm-up. It only measures parsing.

| Project | Accepted | Parse | Checks | Combined | Compiler parse |
| --- | ---: | ---: | ---: | ---: | ---: |
| TypeScript | 709 | 2,839 → 2,215 | 1,954 → 944 | 4,745 → 3,252 | 522 |
| VS Code | 3,077 | 5,435 → 4,678 | 3,839 → 2,072 | 9,519 → 6,853 | 895 |
| Angular | 3,436 | 3,625 → 2,783 | 2,533 → 1,231 | 6,173 → 4,065 | 589 |
| Grafana | 5,236 | 4,452 → 3,392 | 3,089 → 1,514 | 7,390 → 5,004 | 706 |

The largest reduction was in the checks. Seedbed's parser still took about 4.2 to
5.2 times as long as the compiler on this machine. Scheduling varied during the run.
For instance, Angular combined times ranged from 6.10 to 6.89 s at baseline and
4.00 to 4.07 s after optimization.

## Reproduction

The machine was a shared DGX Spark running Linux AArch64. Rust 1.96.0 used the
workspace release profile. The compiler comparison used Node 26.13.1 and TypeScript
6.0.3. Walk regular files ending in `.ts`, `.tsx`, `.mts` or `.cts` under these paths,
including tests and declarations. Use raw files, without rewriting directives or
splitting virtual files. Never execute project code.

| Project | Revision and directory |
| --- | --- |
| TypeScript | [050880ce, src](https://github.com/microsoft/TypeScript/tree/050880ce59e30b356b686bd3144efe24f875ebc8/src) |
| VS Code | [19e0f9e6, src](https://github.com/microsoft/vscode/tree/19e0f9e681ecb8e5c09d8784acaa601316ca4571/src) |
| Angular | [40e2b5b4, packages](https://github.com/angular/angular/tree/40e2b5b4d13792ed7c46a1d22afcf6c12ac9c679/packages) |
| Grafana | [4c0e7045, public/app](https://github.com/grafana/grafana/tree/4c0e7045f97f356716755b47183b22e7f12bb4bf/public/app) |

Build the baseline in its own checkout with
`cargo build --locked --release -p seedbed_typescript --example ts_corpus`.
Set `BASE` to that checkout's `target/release/examples/ts_corpus` and `PROJECT`
to the selected project directory. In a Git checkout of this change, `make ts-release` trains
on 1,861 tracked files under `resources/{ast,checks,full,limits}`. It checks every
training verdict again after compilation. The four measured projects are held out.

```sh
make ts-release
PGO="target/ts-pgo/$(rustc --print host-tuple)/release/examples/ts_corpus"
find "$PROJECT" -type f \( -name '*.ts' -o -name '*.tsx' -o -name '*.mts' -o -name '*.cts' \) | LC_ALL=C sort > files
/usr/bin/time -f '%U %S %e %M' taskset -c 18 "$BASE" < files > before
/usr/bin/time -f '%U %S %e %M' taskset -c 18 "$PGO" < files > after
cut -f1 before | cmp files -
cut -f1,3- before > expected
cut -f1,3- after | cmp expected -
```

For separate parse, check and combined timings, pass a positive repetition count as
the first argument. This mode retains accepted inputs to exclude disk access from
the timed loops. `make ts-tools`, then `make ts-bench TS_CORPUS="$PROJECT"` and
`make ts-bench-pgo TS_CORPUS="$PROJECT"` compare each build with
`ts.createSourceFile` over seven measured repetitions.
