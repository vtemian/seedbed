<p align="center">
  <img src=".github/seedbed.svg" alt="Seedbed" width="290" />
</p>

<p align="center">
  <strong>Lean + Rust</strong><br />
  Write the grammar in Lean. Run the parser in Rust. Prove they agree.
</p>

<p align="center">
  <a href="#getting-started">Getting Started</a> &middot;
  <a href="#language-coverage">Language Coverage</a> &middot;
  <a href="rattle/README.md">Seedbed in Rattle</a>
</p>

---

> **Lean + Rust** (this page) &nbsp; Seedbed checks Python projects with a single Rust binary.
> Its parser is one of six [language projects](#language-coverage) with proofs in Lean.
>
> **[Rattle](rattle/README.md)** &nbsp; The same six languages have separate parser
> implementations with Rattle contracts and AnTT proofs.

## What it looks like

Where does the comma belong in a Python `assert`? It can introduce a message or
separate the elements of a tuple.

| Source | Test | Message |
| --- | --- | --- |
| [`assert x, "m"`][message] | Name `x` | String `"m"` |
| [`assert (x, y)`][tuple] | Tuple `(x, y)` | None |

The [Lean grammar][grammar] makes the comma and the expression that follows it optional
as a pair.

```lean
def assert_stmt : Peg Rule := rule
  [[tok .KwAssert, ref .expression, opt (seq [tok .Comma, ref .expression])]]
```

The [Rust parser][parser] reads the test first. In the second example it consumes the
comma inside the tuple, leaving no message. The [proof for this rule][step] covers both cases.
[`parse_assert_stmt_spec`][theorem] connects it to the rest of the grammar.

## Getting Started

With [rustup](https://rustup.rs/) installed, run these commands from the repository root.
The first prints the tree for `assert x, "m"` with byte offsets. The second explains a lint rule.

```sh
cargo run --quiet --locked -p seedbed_python --example tree -- \
  crates/seedbed_python/resources/ast/simple/assert_stmt__2.py
cargo run --quiet --locked -p seedbed_cli --bin seedbed -- explain no-comments
```

### Compare with CPython

With CPython 3.14.10 available as `python3.14`, run the six accepted and five rejected
examples for this rule. The comparison checks the trees of accepted files and requires
both parsers to reject the others.

```sh
make ast ONLY=simple/assert_stmt
```

### Check the proofs

Install [elan](https://github.com/leanprover/elan) for Lean and Lake. The full suite
also needs Node.js 26.13.1 with npm and the Python version above.

```sh
make tools ts-tools    # Install Charon, Aeneas and the TypeScript compiler
make check             # Run tests, compare parsers, regenerate translations and check proofs
```

To check just the Python file theorem and its dependencies using the committed translation,
run `(cd lean && lake build --wfail Proofs.CheckedFileTokenize)` after `make tools`.

## Architecture

```text
seedbed/
├── crates/           Rust parsers, Python project analysis, lint rules and CLI
├── lean/
│   ├── Spec/         Grammars, tree definitions and syntax checks
│   ├── Seedbed*/     Lean functions generated from the Rust crates
│   └── Proofs/       Theorems relating those functions to the specifications
├── tools/            Generators and comparisons with reference implementations
└── rattle/           Rattle packages and AnTT proofs
```

### Verification

```text
Rust source → Charon → LLBC → Aeneas → Lean functions
                                             ↕ proofs
                                       Lean specification
```

Charon extracts an intermediate representation from the Rust compiler. Aeneas translates
it to Lean. `make verify` repeats the translation, checks it against the committed files
and asks Lean to check the proofs.

For Python, [`tokenize_then_parse_checked_correct`][file] starts with source bytes.
On success the tokens agree with the lexical specification, the tree represents a module
through end of file, and the module passes the specified syntax checks.
The theorem assumes enough space for token offsets. [`CheckedAgrees`][contract] separates
invalid syntax from depth exhaustion and leaves `TooLarge` unconstrained.

These proofs concern the translated parsers. Comparisons with CPython and TypeScript
test compatibility with those compilers. The [Python lint rules][rules] have their own
[tests](crates/seedbed_rules/resources/).

### Language Coverage

| Language | What the proofs cover |
| --- | --- |
| [Python][file] | Tokenization, parsing and syntax checks for a complete module |
| [TypeScript and TSX][ts] | Source files, syntax checks and which diagnostic wins |
| [JavaScript and JSX][js] | JavaScript mode in the TypeScript parser and selected early errors |
| [CSS][css] | Stylesheet parsing and reconstruction of the original bytes from the tree |
| [PHP][php] | An initial grammar for mixed HTML and `echo` statements, plus scanner operations |
| [Rust 2024][rs] | Lexical rules and an initial grammar for `fn main() {}` |

## Tech Stack

| Component | Version |
| --- | --- |
| [Rust](rust-toolchain.toml) | 1.96.0 |
| [Lean](lean/lean-toolchain) | 4.36.0 |
| [Charon and Aeneas](tools/aeneas.sha256) | `nightly-2026.12.11-0a8562f` |
| [CPython](tools/python-oracle-version) | 3.14.10 |
| [TypeScript](tools/typescript/package.json) | 6.0.3 on Node.js 26.13.1 |

## License

The [Rust workspace](Cargo.toml) declares MIT. The [Python grammar][psf],
[Ruff fixtures][ruff] and [Unicode data][unicode] carry their own notices.

[message]: crates/seedbed_python/resources/ast/simple/assert_stmt__2.py
[tuple]: crates/seedbed_python/resources/ast/simple/assert_stmt__3.py
[grammar]: lean/Spec/Grammar.lean#L304-L305
[parser]: crates/seedbed_python/src/parser/statement.rs#L612-L644
[step]: lean/Proofs/Parser/AssertStmt.lean
[theorem]: lean/Proofs/Parser/Assembly.lean#L1168-L1171
[file]: lean/Proofs/CheckedFileTokenize.lean
[contract]: lean/Proofs/CheckedFile.lean
[rules]: crates/seedbed_rules/inventory.tsv
[ts]: lean/Proofs/TypeScript/Parser/FullCheckRead.lean
[js]: plans/2026-12-29-javascript-coverage.md
[css]: lean/Proofs/CSS/Checked.lean
[php]: plans/2026-12-29-php-coverage.md
[rs]: plans/2026-12-29-rust-2024-coverage.md
[psf]: crates/seedbed_python/grammar/LICENSE
[ruff]: crates/seedbed_rules/resources/ruff/LICENSE
[unicode]: tools/unicode/LICENSE
