<p align="center">
  <img src="../.github/seedbed.svg" alt="Seedbed" width="290" />
</p>

<p align="center">
  <strong>Rattle</strong><br />
  Six parsers written in Rattle, with contracts checked in AnTT.
</p>

<p align="center">
  <a href="#getting-started">Getting Started</a> &middot;
  <a href="#language-coverage">Language Coverage</a> &middot;
  <a href="../README.md">Lean + Rust</a>
</p>

---

> **Rattle** (this page) &nbsp; Each parser lives alongside its specifications and proofs.
> The six packages share a [Bazel workspace](MODULE.bazel).
>
> **[Lean + Rust](../README.md)** &nbsp; The repository root covers the Rust parsers,
> their translations into Lean and the Python command-line tool.

## What it looks like

Can a tokenizer process several bytes at once without changing a single token?
The [Python package](python/README.md) exposes both `tokenize` and `tokenize_batched`.
A [separate caller][caller] runs both on the same input and states the guarantee in one line.

```text
ensures agreement { result.0 ≡ result.1 }
```

The [AnTT proof][agreement] covers every byte slice. Both functions return the same tokens
with the same byte ranges, or the same lexical error. The caller’s `exact` clause also
requires each result to match the [token stream specification][tokens].

For example, the four bytes `if x` contain no newline. Both tokenizers still emit one.
The [example proof][example] fixes the exact offsets, including the two empty ranges at EOF.

| Token | Start byte | End byte (exclusive) |
| --- | ---: | ---: |
| `KwIf` | 0 | 2 |
| `Name` | 3 | 4 |
| `Newline` | 4 | 4 |
| `EndOfFile` | 4 | 4 |

## Getting Started

Use **x86-64 Linux with AVX2** and **trusted inputs only**. Anthropic's
[Rattle](https://github.com/anthropics/rattle) is an unmaintained research preview.
Read the [threat model][trust] for the assumptions about the compiler, checker and hardware.

### Build

From the repository root, [bootstrap the pinned compiler][bootstrap] once. You need
rustup, GCC, Bash 4.4 or newer, GNU coreutils 8.31 or newer and Bazelisk installed as
`bazel`. Allow about 32 GiB of RAM and four to six hours on 12 cores.

```sh
git clone https://github.com/anthropics/rattle.git .tools/rattle
git -C .tools/rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd .tools/rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd .tools/rattle/rattle && ./bootstrap.sh)
```

### Compare the tokenizers

Run both versions on the same file. Each prints the four rows above.

```sh
make -C rattle/python build
input=$(mktemp)
printf 'if x' > "$input"
rattle/bazel-bin/python/tokens "$input"
rattle/bazel-bin/python/tokens "$input" --batched
rm "$input"
```

### Check the proofs

```sh
make -C rattle/python verify-native
```

This runs five test targets and verifies the caller against the Python library's
contracts. It needs only the Rattle toolchain and this workspace. The separate
[`verify` target](python/README.md#verification) compares the Rattle implementation
with the translated reference. The repository's top-level `make check` runs neither target.

## Architecture

```text
rattle/
├── MODULE.bazel      Shared workspace and local Rattle toolchain
├── python/
│   ├── src/          Tokenizer, parser, syntax checks and contracts
│   ├── specs/        AnTT definitions of the expected results
│   ├── proofs/       Proofs of the library contracts
│   ├── obligations/  Separate caller and proofs using the public contracts
│   └── examples/     Token and tree printers, benchmarks and project checks
├── typescript/       TypeScript and TSX
├── javascript/       JavaScript and JSX using the shared TypeScript grammar
├── css/              Stylesheets
├── php/              Mixed PHP and HTML
└── rust/             Rust 2024
```

### Verification

```text
Rattle function + contract → proof obligations → AnTT checker
                                                      ↑
                                           specifications and proofs
```

The contract states what a caller can rely on. For instance, the Python caller can use
the tokenizer agreement proof without inspecting either loop. Comparisons with external
compilers test language compatibility separately. The TypeScript package records
[known differences](typescript/README.md#known-differences) alongside its proofs.

### Language Coverage

| Package | What the proofs cover | Setup |
| --- | --- | --- |
| [Python][py] | Exact token streams, parser invariants and syntax checks | [Build][py-build] |
| [TypeScript and TSX][ts] | Tree or first error with a depth limit of 256 | [Build][ts-build] |
| [JavaScript and JSX][js] | Grammar derivations for successful parses | [Build][js-build] |
| [CSS][css] | Lossless trees even for malformed CSS and invalid UTF-8 | [Build][css-build] |
| [PHP][php] | Tree rows or the first error for mixed PHP and HTML | [Build][php-build] |
| [Rust 2024][rs] | Termination, token spans and unexpanded tree structure | [Build][rs-build] |

## Tech Stack

| Component | Role |
| --- | --- |
| [Rattle][rattle] | Parser implementations and function contracts at revision `3237c14` |
| [AnTT][antt] | Specifications, proofs and proof checking |
| [Bazel 9.3.1](.bazelversion) | Builds and tests through Bazelisk |

## License

The upstream [Rattle toolchain][license] uses Apache 2.0. The PHP package includes the
[Zend license](php/ZEND-LICENSE) for its grammar tables.

[caller]: python/obligations/src/lib.rt
[agreement]: python/obligations/proofs/Lib.antt
[tokens]: python/specs/TokenStream.antt
[example]: python/specs/StreamExamples.antt
[trust]: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md
[bootstrap]: https://github.com/anthropics/rattle/blob/main/rattle/README.md#building-from-source
[py]: python/README.md
[py-build]: python/README.md#build
[ts]: typescript/README.md
[ts-build]: typescript/README.md#reproduce
[js]: javascript/README.md
[js-build]: javascript/README.md#build
[css]: css/README.md
[css-build]: css/README.md#build
[php]: php/README.md
[php-build]: php/README.md#build
[rs]: rust/README.md
[rs-build]: rust/README.md#build-and-test
[rattle]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle
[antt]: https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt
[license]: https://github.com/anthropics/rattle/blob/main/LICENSE
