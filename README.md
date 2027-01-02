<p align="center">
  <img src=".github/seedbed.svg" alt="Seedbed" width="290" />
</p>

<p align="center">
  <strong>Lean + Rust</strong><br />
  Seedbed is a toolchain for setting and enforcing guardrails for AI coding agents.
</p>

<p align="center">
  <a href="#performance">Performance</a> &middot;
  <a href="#getting-started">Getting Started</a> &middot;
  <a href="#language-coverage">Language Coverage</a> &middot;
  <a href="rattle/README.md">Seedbed in Rattle</a>
</p>

---

> Seedbed’s Rust parser took **31.1% less time than Ruff’s Python parser** on
> [24,868 files across five projects][results].

Give an agent a rule like “keep database imports out of the API.” Seedbed checks the
agent’s edits locally and in CI, then points to the code that broke the rule.

The **Python** CLI includes [517 rules][rules]. Guardrails for **TypeScript, JavaScript,
CSS, PHP and Rust** are in progress. For each language, we’re building a tokenizer,
a parser and syntax checks in Rust, with proofs in Lean. The [Rattle](rattle/README.md)
directory contains a second implementation.

## Performance

The [benchmark][bench] measures how long it takes to tokenize, parse, check syntax and
discard the trees for Django, pandas, SymPy, PyTorch and Home Assistant. It excludes
file reads, lint rules and type checking.

| Python parser | Parsing time | Peak memory |
| --- | ---: | ---: |
| **Seedbed (Rust)** | **1.762 s** | 35.76 MiB |
| Ruff (`ruff_python_parser` 0.0.15) | 2.557 s | 12.96 MiB |

Both builds used the same 68 training files for profile-guided optimization.
The [20-round benchmark][results] ran each project in a fresh process on a Ryzen 5 3600,
largest files first. The table sums the five median times and reports the highest
per-project median for peak memory (RSS).

Comparisons with other toolchains are in progress.

## What it looks like

An agent adds `import pkg.store` to an API endpoint. The store imports SQLAlchemy.
This rule in `pyproject.toml` catches the dependency even though the endpoint never
imports SQLAlchemy directly.

```toml
[tool.seedbed]
source = ["src"]

[[tool.seedbed.imports.contracts]]
name = "Api"
type = "forbidden"
source_modules = ["pkg.api"]
forbidden_modules = ["sqlalchemy"]
```

`seedbed check` exits with code 1 and reports the [import chain][imports] starting at
`src/pkg/api/query.py:1:1`.

```text
pkg.api.query -> pkg.store -> sqlalchemy
```

## Getting Started

With [rustup](https://rustup.rs/) installed, build the CLI from the repository root.
The [example project][demo] contains two intentional import violations. Expect exit code 1.

```sh
cargo build --locked -p seedbed_cli --bin seedbed
export PATH="$PWD/target/debug:$PATH"
(cd crates/seedbed_rules/resources/structure/import-contracts/bad__4 && seedbed check)
```

### Use it with an agent

In your Python project, set [`tool.seedbed.source`][config] to your source directories.
Run `seedbed survey` to review existing findings. To allow those findings while preventing
new ones, run `seedbed baseline` once and commit `seedbed/baseline.json`.

Have the agent run `seedbed check --format json` after edits. It prints one object per
finding. Run `seedbed check` in CI without file arguments so project rules can follow
imports across files. Use `seedbed explain import-contracts` for advice on the example above.

### Compare with CPython

With CPython 3.14.10 available as `python3.14`, run the six accepted and five rejected
examples for Python’s [`assert` statement](#from-grammar-to-proof). Both parsers must produce
matching trees for the accepted files and reject the others.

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

The tokenizer turns source bytes into tokens. The parser builds a syntax tree. For
Python, Seedbed resolves names, builds a project-wide import graph and runs the rules.
That graph connects the endpoint to SQLAlchemy in the example above.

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

### From grammar to proof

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

| Language | Guardrails | What the parser proofs cover |
| --- | --- | --- |
| [Python][file] | [CLI](#getting-started) | Tokenization, parsing and module syntax checks |
| [TypeScript and TSX][ts] | In progress | Source files, syntax checks and diagnostic priority |
| [JavaScript and JSX][js] | In progress | JavaScript parsing and selected early errors |
| [CSS][css] | In progress | Stylesheet parsing and reconstruction of the original bytes |
| [PHP][php] | In progress | An initial grammar for HTML and `echo`, plus scanner operations |
| [Rust 2024][rs] | In progress | Lexical rules and an initial grammar for `fn main() {}` |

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

[demo]: crates/seedbed_rules/resources/structure/import-contracts/bad__4/
[imports]: crates/seedbed_rules/resources/structure/import-contracts/bad__4.txt
[config]: AGENTS.md#config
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
[bench]: rattle/python/README.md#five-python-projects
[results]: https://github.com/vtemian/seedbed/pull/14
