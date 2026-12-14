# The entire Python grammar, verified

Date: 2026-12-11. Repo: `/Users/whitemonk/projects/ai/seedbed` (GitHub `vtemian/seedbed`, branch `main`).

## Goal

A hand-written Rust tokenizer and parser for the whole Python 3.14 grammar that builds a
CPython-shaped syntax tree, agrees with CPython on real code, and is proved in Lean, rule by
rule, to implement CPython's grammar.

## Approach

Finish the tokenizer for all of Python's lexical rules, checking it against CPython's `tokenize`
and proving it against a lexical specification written in Lean. Then write one `parse_<rule>`
function for each of the 199 grammar rules a Python file can reach, in the style of CPython's own
generated parser (alternatives in order, backtracking, memoisation, left recursion by growing a
seed), each one tested against `ast.parse` on fixtures and proved equal to the meaning of its rule
in a Lean transcription of `python.gram`. A coverage check in `make check` holds the line: every
rule must have a function and a theorem, or be listed as pending, and the lists only shrink.

## Tech stack

- Rust 1.96.0, edition 2024, `#![no_std]` plus `alloc`, in `crates/seedbed_python`.
- Charon and Aeneas (pinned release in the `Makefile`), Lean 4 `v4.36.0`, Mathlib `v4.36.0`.
- CPython 3.14 as the oracle: `/opt/homebrew/bin/python3.14` (`tokenize`, `ast`).
- CPython 3.14's `Grammar/python.gram`, `Grammar/Tokens` and `Parser/Python.asdl`, vendored.
- Python standard library for tools. GNU make.

## Decisions already made by Vlad (2026-12-11)

- The parser is hand-written and proved rule by rule. Not a generic grammar interpreter, not a
  parser generator.
- Python 3.14 grammar only. No "needs Python 3.N" reporting; every `CHECK_VERSION` is dropped.
- The parser builds the AST directly, with the tree-building actions inside the rule functions.
- Everything is planned now, in this document.
- Standing rules: own tokenizer and parser, never ruff, tree-sitter or `attic/`; Makefile as the
  runner; no comments in any file; `AGENTS.md` and never `CLAUDE.md`; no tests for `tools/`.

## What is and is not written out in this plan

Vlad asked for everything in full. This plan writes out every phase, batch and task, and gives
each of the 199 rules its own task carrying the exact grammar text it must implement. Complete
code is given only where it could be run before the plan was written: the coverage tool, the
vendored grammar files and the Makefile wiring (Phase 0). The parse functions and the proofs are
not pre-written. Roughly 10,000 to 15,000 lines of Rust and, extrapolating from the tokenizer
slice (883 lines of Lean for 372 lines of Rust, for much simpler properties), 40,000 to 70,000
lines of Lean cannot be written ahead of the toolchain and come out right. For those tasks the
grammar rule, the oracle and the theorem are the exact specification, and Phase 1 exists to
produce the code and proof templates that every later batch copies.

Nothing like this has been done before at this size. The research behind this plan found no
verified hand-written parser for a full language grammar, and Aeneas has only been shown on groups
of 4 mutually recursive functions. Phase 1 tests exactly that, on 24 real rules, and ends in a
gate where Vlad decides whether to continue.

## Rules every agent must follow

- Read `AGENTS.md` first. It is the law for this repo, and Phase 1 adds the parser and proof
  templates to it.
- No comments anywhere: Rust (including `///` and `//!`), TOML, Python, shell, Makefile, Lean.
- `make check` is the full gate. Use rustup's cargo (`export PATH=$HOME/.cargo/bin:$PATH`).
- The oracle is `python3.14`. Never use another Python version to judge tokens or trees.
- No `sorry`, `admit`, `axiom`, `native_decide`, `omega` or `set_option` in hand-written Lean.
- Never edit `lean/SeedbedPython/`; run `make translate`.
- Any command that runs `lake` must run it as
  `env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake ...`. Inside a git hook, a bare `lake`
  rewrites this repository's remote.
- Aeneas has no model for `Vec::pop`, `clear`, `truncate`, `first`, `last`, `remove`, for
  `u8::is_ascii_*`, or for function pointers. Use `len`, indexing, `push` and explicit
  comparisons; dispatch with `match`.
- No variable may share a name with a module (`lexer`, `parser`, `tree`, `token`): the generated
  Lean will not compile. Call the value `state`.
- Never weaken a theorem, delete a fixture, add a rule to a pending list or relax a check to get
  past a failure. Stop and report.
- Do not touch `attic/` or `corpus/`.

## Shared conventions

These are referred to by letter from the tasks below.

### A. The rule function

One function per grammar rule, named `parse_<rule>`, in the file the task names. It tries the
rule's alternatives in the order the grammar lists them and returns the first that matches. It
never consumes input on failure: the caller's position is unchanged. Only the alternatives that
are not `invalid_*` are implemented. The exact signature, the result type and the helper
functions are fixed by Phase 1 and recorded in `AGENTS.md`; they must provide:

- a three-way result: matched (tree node and new position), no match, or hard failure;
- token tests by kind, hard keywords by kind, soft keywords (`match`, `case`, `type`, `_`) as a
  `Name` token whose source text equals the keyword;
- positive and negative lookahead (`&e`, `!e`) that never move the position;
- cut (`~`): once passed, a failure of the alternative makes the whole rule fail without trying
  the later alternatives;
- forced tokens (`&&':'`): a mismatch is a hard failure;
- repetition (`e*`, `e+`), gather (`sep.e+`) and optional (`[e]`, `e?`) as plain loops and
  branches, with the inner loop in its own function;
- memoisation for rules marked `(memo)` and for left-recursive rules, keyed by rule and position;
- left recursion by CPython's method: store "no match" in the memo, parse the alternatives, and
  repeat while each round ends further right than the last;
- a recursion depth counter that turns runaway nesting into a hard failure;
- tree nodes pushed into the arena and referred to by `NodeId`, with the byte range from the
  first token to the end of the last token consumed.

The action in braces after each alternative is CPython's C code for building the tree node. It is
the specification of the node to build: same node kind, same children, same range. The helper
functions it names (`_PyPegen_*`) are in CPython's `Parser/action_helpers.c` and `Parser/pegen.c`
(https://github.com/python/cpython/tree/3.14/Parser); port only what the rule needs, as plain
functions in `crates/seedbed_python/src/parser/action.rs`.

### B. Fixtures and the oracle

Every rule function is written test first.

1. Add fixtures: `crates/seedbed_python/resources/ast/<group>/<rule>__<n>.py`, at least one per
   alternative of the rule, each a complete Python file that makes the parser take that
   alternative. Where the rule can reject input the rest of the grammar would not catch, add
   `crates/seedbed_python/resources/reject/<group>/<rule>__<n>.py`.
2. Run `make ast ONLY=<group>/<rule>`. It must fail, reporting for each new fixture that seedbed
   does not parse it or that the trees differ. A fixture that passes before the function is
   written proves nothing: replace it.
3. Replace the stub body of `parse_<rule>` with the implementation.
4. Run `make ast ONLY=<group>/<rule>` again. It must print that every fixture matches.
5. Remove the rule's name from `crates/seedbed_python/grammar/pending_functions.txt`.

`make ast` (built in Phase 3) parses each file under `resources/ast` with seedbed and with
`python3.14`'s `ast.parse`, and compares node kinds, child structure, names, operators, expression
contexts and source ranges. For files under `resources/reject` both must refuse the file.

### C. The proof

Every rule has a theorem named `parse_<rule>_spec` in `lean/Proofs/Parser/`. Its exact shape is
fixed by Phase 1 and recorded in `AGENTS.md`; it must say:

- the function returns for every input (no panic, no overflow, termination);
- the arena only grows, and every node that existed before is unchanged;
- the memo table stays correct: every entry equals what the specification gives for that rule and
  position;
- the result equals the specification: matched with a node whose meaning is the specification's
  tree and the same end position, or no match exactly when the specification does not match, or a
  hard failure exactly when the specification fails hard.

The specification is `lean/Spec/`: a PEG semantics, the grammar transcribed mechanically from
`python.gram`, and the tree-building actions written in Lean (Phase 4). When the theorem is
proved, remove the rule's name from `crates/seedbed_python/grammar/pending_proofs.txt`.

### D. Pending lists

`crates/seedbed_python/grammar/pending_functions.txt` and `pending_proofs.txt` list rules that are
not done. `make grammar` fails if a required rule has neither a function nor a pending entry, if a
stub (`not_yet(`) is not listed, or if a finished function or theorem is still listed. Names are
only ever removed from these files. Both are empty when this plan is finished.

## Batches

71 batches in 8 phases. Batches run in order; each depends on the ones before it.
Batch 2 ends in a gate for Vlad. `/ship-it` runs the project's full quality gate
(`make check`) on the branch right before each merge; tasks only run the targeted command they
name. Merge after every batch, or after each pair of rule and proof batches.

| Batch | Phase | Model | What | Files |
|---|---|---|---|---|
| 1 | 0 | sonnet | Vendor the grammar, add the coverage check, switch the oracle to 3.14 | `crates/seedbed_python/grammar/**`, `tools/check_grammar.py`, `tools/diff_tokens.py`, `Makefile`, `AGENTS.md` |
| 2 | 1 | opus | Spike: 24 rules end to end, with templates and measurements | `crates/seedbed_python/src/{tree,parser}.rs`, `crates/seedbed_python/src/parser/**`, `lean/Spec/**`, `lean/Proofs/Parser/**`, `AGENTS.md` |
| 3 | 2 | opus | Tokenizer: token kinds, all operators, hard keywords | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 4 | 2 | opus | Tokenizer: numbers | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 5 | 2 | opus | Tokenizer: names outside ascii | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 6 | 2 | opus | Tokenizer: string and bytes literals | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 7 | 2 | opus | Tokenizer: f-strings and t-strings | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 8 | 2 | opus | Tokenizer: line structure in full | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 9 | 2 | opus | Tokenizer: source text rules | `crates/seedbed_python/src/{token,lexer,error}.rs`, `crates/seedbed_python/src/lexer/**`, `crates/seedbed_python/resources/tokens*/**`, `tools/diff_tokens.py`, `lean/Proofs/{Spec,Cursor,Tokenize}.lean` |
| 10 | 2 | opus | Tokenizer against the standard library | `tools/corpus_tokens.py`, `Makefile`, tokenizer files, `AGENTS.md` |
| 11 | 2 | opus | Lexical specification: names, keywords, numbers and operators | `lean/Spec/Lexical/**`, `lean/Proofs/Lexical/**`, `crates/seedbed_python/grammar/theorems.txt` |
| 12 | 2 | opus | Lexical specification: strings, f-strings and t-strings | `lean/Spec/Lexical/**`, `lean/Proofs/Lexical/**`, `crates/seedbed_python/grammar/theorems.txt` |
| 13 | 2 | opus | Lexical specification: line structure | `lean/Spec/Lexical/**`, `lean/Proofs/Lexical/**`, `crates/seedbed_python/grammar/theorems.txt` |
| 14 | 3 | opus | Tree types from Python.asdl | `tools/gen_tree.py`, `crates/seedbed_python/src/tree.rs`, `Makefile` |
| 15 | 3 | opus | Tree comparison with CPython's ast | `crates/seedbed_python/examples/tree.rs`, `tools/diff_ast.py`, `crates/seedbed_python/resources/{ast,reject}/**`, `Makefile`, `AGENTS.md` |
| 16 | 4 | opus | Grammar transcription generated from python.gram | `tools/gen_lean_grammar.py`, `lean/Spec/Grammar.lean`, `lean/Spec/Peg.lean`, `Makefile` |
| 17 | 5 | sonnet | Stubs for every rule | `tools/gen_stubs.py`, `crates/seedbed_python/src/parser/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 18 | 6 | sonnet | Rules: finish the spine | `crates/seedbed_python/src/parser/{statement,expression,action}.rs`, `crates/seedbed_python/resources/**/spine/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 19 | 6 | opus | Proofs: the spine | `lean/Spec/Actions/Spine.lean`, `lean/Proofs/Parser/Spine.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 20 | 6 | sonnet | Rules: comparison | `crates/seedbed_python/src/parser/{expression,action}.rs`, `crates/seedbed_python/resources/**/comparison/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 21 | 6 | opus | Proofs: comparison | `lean/Spec/Actions/Comparison.lean`, `lean/Proofs/Parser/Comparison.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 22 | 6 | sonnet | Rules: named | `crates/seedbed_python/src/parser/{expression,action}.rs`, `crates/seedbed_python/resources/**/named/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 23 | 6 | opus | Proofs: named | `lean/Spec/Actions/Named.lean`, `lean/Proofs/Parser/Named.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 24 | 6 | sonnet | Rules: display | `crates/seedbed_python/src/parser/{display,action}.rs`, `crates/seedbed_python/resources/**/display/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 25 | 6 | opus | Proofs: display | `lean/Spec/Actions/Display.lean`, `lean/Proofs/Parser/Display.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 26 | 6 | sonnet | Rules: dict | `crates/seedbed_python/src/parser/{display,action}.rs`, `crates/seedbed_python/resources/**/dict/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 27 | 6 | opus | Proofs: dict | `lean/Spec/Actions/Dict.lean`, `lean/Proofs/Parser/Dict.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 28 | 6 | sonnet | Rules: comprehension | `crates/seedbed_python/src/parser/{comprehension,action}.rs`, `crates/seedbed_python/resources/**/comprehension/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 29 | 6 | opus | Proofs: comprehension | `lean/Spec/Actions/Comprehension.lean`, `lean/Proofs/Parser/Comprehension.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 30 | 6 | sonnet | Rules: argument | `crates/seedbed_python/src/parser/{argument,action}.rs`, `crates/seedbed_python/resources/**/argument/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 31 | 6 | opus | Proofs: argument | `lean/Spec/Actions/Argument.lean`, `lean/Proofs/Parser/Argument.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 32 | 6 | sonnet | Rules: fstring | `crates/seedbed_python/src/parser/{string,action}.rs`, `crates/seedbed_python/resources/**/fstring/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 33 | 6 | opus | Proofs: fstring | `lean/Spec/Actions/Fstring.lean`, `lean/Proofs/Parser/Fstring.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 34 | 6 | sonnet | Rules: tstring | `crates/seedbed_python/src/parser/{string,action}.rs`, `crates/seedbed_python/resources/**/tstring/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 35 | 6 | opus | Proofs: tstring | `lean/Spec/Actions/Tstring.lean`, `lean/Proofs/Parser/Tstring.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 36 | 6 | sonnet | Rules: lambda | `crates/seedbed_python/src/parser/{lambda,action}.rs`, `crates/seedbed_python/resources/**/lambda/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 37 | 6 | opus | Proofs: lambda | `lean/Spec/Actions/Lambda.lean`, `lean/Proofs/Parser/Lambda.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 38 | 6 | sonnet | Rules: star_target | `crates/seedbed_python/src/parser/{target,action}.rs`, `crates/seedbed_python/resources/**/star_target/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 39 | 6 | opus | Proofs: star_target | `lean/Spec/Actions/StarTarget.lean`, `lean/Proofs/Parser/StarTarget.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 40 | 6 | sonnet | Rules: target | `crates/seedbed_python/src/parser/{target,action}.rs`, `crates/seedbed_python/resources/**/target/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 41 | 6 | opus | Proofs: target | `lean/Spec/Actions/Target.lean`, `lean/Proofs/Parser/Target.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 42 | 6 | sonnet | Rules: assignment | `crates/seedbed_python/src/parser/{statement,action}.rs`, `crates/seedbed_python/resources/**/assignment/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 43 | 6 | opus | Proofs: assignment | `lean/Spec/Actions/Assignment.lean`, `lean/Proofs/Parser/Assignment.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 44 | 6 | sonnet | Rules: simple | `crates/seedbed_python/src/parser/{statement,action}.rs`, `crates/seedbed_python/resources/**/simple/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 45 | 6 | opus | Proofs: simple | `lean/Spec/Actions/Simple.lean`, `lean/Proofs/Parser/Simple.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 46 | 6 | sonnet | Rules: import | `crates/seedbed_python/src/parser/{import,action}.rs`, `crates/seedbed_python/resources/**/import/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 47 | 6 | opus | Proofs: import | `lean/Spec/Actions/Import.lean`, `lean/Proofs/Parser/Import.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 48 | 6 | sonnet | Rules: branch | `crates/seedbed_python/src/parser/{compound,action}.rs`, `crates/seedbed_python/resources/**/branch/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 49 | 6 | opus | Proofs: branch | `lean/Spec/Actions/Branch.lean`, `lean/Proofs/Parser/Branch.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 50 | 6 | sonnet | Rules: loop_try | `crates/seedbed_python/src/parser/{compound,action}.rs`, `crates/seedbed_python/resources/**/loop_try/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 51 | 6 | opus | Proofs: loop_try | `lean/Spec/Actions/LoopTry.lean`, `lean/Proofs/Parser/LoopTry.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 52 | 6 | sonnet | Rules: parameters | `crates/seedbed_python/src/parser/{parameter,action}.rs`, `crates/seedbed_python/resources/**/parameters/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 53 | 6 | opus | Proofs: parameters | `lean/Spec/Actions/Parameters.lean`, `lean/Proofs/Parser/Parameters.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 54 | 6 | sonnet | Rules: parameter | `crates/seedbed_python/src/parser/{parameter,action}.rs`, `crates/seedbed_python/resources/**/parameter/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 55 | 6 | opus | Proofs: parameter | `lean/Spec/Actions/Parameter.lean`, `lean/Proofs/Parser/Parameter.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 56 | 6 | sonnet | Rules: definition | `crates/seedbed_python/src/parser/{definition,action}.rs`, `crates/seedbed_python/resources/**/definition/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 57 | 6 | opus | Proofs: definition | `lean/Spec/Actions/Definition.lean`, `lean/Proofs/Parser/Definition.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 58 | 6 | sonnet | Rules: type_param | `crates/seedbed_python/src/parser/{type_param,action}.rs`, `crates/seedbed_python/resources/**/type_param/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 59 | 6 | opus | Proofs: type_param | `lean/Spec/Actions/TypeParam.lean`, `lean/Proofs/Parser/TypeParam.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 60 | 6 | sonnet | Rules: match | `crates/seedbed_python/src/parser/{pattern,action}.rs`, `crates/seedbed_python/resources/**/match/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 61 | 6 | opus | Proofs: match | `lean/Spec/Actions/Match.lean`, `lean/Proofs/Parser/Match.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 62 | 6 | sonnet | Rules: literal_pattern | `crates/seedbed_python/src/parser/{pattern,action}.rs`, `crates/seedbed_python/resources/**/literal_pattern/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 63 | 6 | opus | Proofs: literal_pattern | `lean/Spec/Actions/LiteralPattern.lean`, `lean/Proofs/Parser/LiteralPattern.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 64 | 6 | sonnet | Rules: capture_pattern | `crates/seedbed_python/src/parser/{pattern,action}.rs`, `crates/seedbed_python/resources/**/capture_pattern/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 65 | 6 | opus | Proofs: capture_pattern | `lean/Spec/Actions/CapturePattern.lean`, `lean/Proofs/Parser/CapturePattern.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 66 | 6 | sonnet | Rules: sequence_pattern | `crates/seedbed_python/src/parser/{pattern,action}.rs`, `crates/seedbed_python/resources/**/sequence_pattern/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 67 | 6 | opus | Proofs: sequence_pattern | `lean/Spec/Actions/SequencePattern.lean`, `lean/Proofs/Parser/SequencePattern.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 68 | 6 | sonnet | Rules: mapping_pattern | `crates/seedbed_python/src/parser/{pattern,action}.rs`, `crates/seedbed_python/resources/**/mapping_pattern/**`, `crates/seedbed_python/grammar/pending_functions.txt` |
| 69 | 6 | opus | Proofs: mapping_pattern | `lean/Spec/Actions/MappingPattern.lean`, `lean/Proofs/Parser/MappingPattern.lean`, `crates/seedbed_python/grammar/pending_proofs.txt` |
| 70 | 7 | opus | Whole-file theorem and corpus agreement | `lean/Proofs/Parser/File.lean`, `tools/corpus_ast.py`, `Makefile`, `crates/seedbed_python/grammar/theorems.txt` |
| 71 | 7 | sonnet | Measurements and write-up | `AGENTS.md`, `crates/seedbed_python/benches/**` or `examples/**`, `Makefile` |
| 72 | 7 | opus | Syntax checks after parse (runs before Batch 71) | `crates/seedbed_python/src/check.rs`, `lean/Spec/Checks.lean`, `lean/Proofs/Check.lean`, `crates/seedbed_python/grammar/theorems.txt`, `AGENTS.md` |

---

## Phase 0: groundwork

### Batch 1 (model: sonnet)

#### Task 1.1: vendor CPython's grammar files

Copy these three files from `plans/assets/2026-12-11-full-python-grammar/` to
`crates/seedbed_python/grammar/`, byte for byte:

| File | SHA-256 |
|---|---|
| `python.gram` | `ee2b23907b8e603f62edd7723fb618b4eb5f2100029a5b0ff6cf92c5fc305991` |
| `Tokens` | `df3d2cdd8228a17594316b6feda01e3ea5c3fc2c679778cd7864398540bb3423` |
| `Python.asdl` | `d99947489df24a9a1121549e44138aa91408517755177dcb40ff54db1dae564a` |

They are CPython 3.14's `Grammar/python.gram`, `Grammar/Tokens` and `Parser/Python.asdl`. These
files keep their own comments; the no-comments rule is about what we write.

Download CPython's licence to `crates/seedbed_python/grammar/LICENSE`:
`curl -fsSL https://raw.githubusercontent.com/python/cpython/3.14/LICENSE -o crates/seedbed_python/grammar/LICENSE`.

Prove it: `shasum -a 256 crates/seedbed_python/grammar/python.gram crates/seedbed_python/grammar/Tokens crates/seedbed_python/grammar/Python.asdl`
prints the three hashes above.

#### Task 1.2: the coverage tool

Create `tools/check_grammar.py` (also at `plans/assets/2026-12-11-full-python-grammar/check_grammar.py`):

````python
from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "crates" / "seedbed_python" / "grammar"
PARSER = ROOT / "crates" / "seedbed_python" / "src"
PROOFS = ROOT / "lean" / "Proofs"
START = "file"
HEADER = re.compile(r"^([a-z_][a-z0-9_]*)(\[[^\]]*\])?\s*(\(memo\))?\s*:(.*)$")
SECTION = re.compile(r"^# ([A-Z][A-Za-z &]+)$")
WORD = re.compile(r"[a-z_][a-z0-9_]*")


@dataclass(frozen=True)
class Rule:
    name: str
    section: str
    memo: bool
    line: int
    text: str


def strip_actions(text: str) -> str:
    out: list[str] = []
    depth = 0
    quote = ""
    for char in text:
        if quote:
            quote = "" if char == quote else quote
            continue
        if depth == 0 and char in "'\"":
            quote = char
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        elif depth == 0:
            out.append(char)
    return "".join(out)


def strip_comment(line: str) -> str:
    quote = ""
    for index, char in enumerate(line):
        if quote:
            quote = "" if char == quote else quote
        elif char in "'\"":
            quote = char
        elif char == "#":
            return line[:index]
    return line


def read_rules(path: Path) -> list[Rule]:
    rules: list[Rule] = []
    section = "Start"
    name = ""
    memo = False
    start = 0
    body: list[str] = []
    for number, raw in enumerate(path.read_text().splitlines(), start=1):
        heading = SECTION.match(raw)
        header = HEADER.match(raw)
        if (heading or header) and name:
            rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
            name = ""
        if heading:
            section = heading.group(1).strip().title()
        elif header:
            name, memo, start, current = header.group(1), bool(header.group(3)), number, section
            body = [raw]
        elif name and not raw.startswith("#"):
            body.append(raw)
    if name:
        rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
    return rules


def references(rule: Rule, names: set[str]) -> set[str]:
    lines = [strip_comment(line) for line in rule.text.splitlines()]
    text = strip_actions("\n".join(lines).split(":", 1)[1])
    text = re.sub(r"[a-z_][a-z0-9_]*(\[[^\]]*\])?=", "", text)
    return {word for word in WORD.findall(text) if word in names}


def required(rules: list[Rule]) -> list[Rule]:
    kept = {rule.name: rule for rule in rules if not rule.name.startswith("invalid_")}
    names = set(kept)
    seen: set[str] = set()
    stack = [START]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(references(kept[name], names) - seen)
    return [rule for rule in rules if rule.name in seen]


def sources(folder: Path, suffix: str) -> str:
    if not folder.exists():
        return ""
    return "\n".join(path.read_text() for path in sorted(folder.rglob(f"*{suffix}")))


def listed(path: Path) -> list[str]:
    if not path.exists():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def check_functions(wanted: list[str], rust: str, waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        written = re.search(rf"\bfn parse_{name}\b", rust) is not None
        stub = re.search(rf"\bfn parse_{name}\b[^{{;]*\{{\s*not_yet\(", rust) is not None
        if not written and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no function `parse_{name}` and is not listed as pending")
        elif stub and name not in waiting:
            rows.append(f"{shown}: `parse_{name}` is a stub but `{name}` is not listed as pending")
        elif written and not stub and name in waiting:
            rows.append(f"{shown}: `parse_{name}` is written: remove `{name}` from this file")
    return rows


def check_proofs(wanted: list[str], lean: str, waiting: set[str], shown: str) -> list[str]:
    rows = []
    for name in wanted:
        proved = re.search(rf"\btheorem parse_{name}_spec\b", lean) is not None
        if not proved and name not in waiting:
            rows.append(f"{shown}: grammar rule `{name}` has no theorem `parse_{name}_spec` and is not listed as pending")
        elif proved and name in waiting:
            rows.append(f"{shown}: `parse_{name}_spec` is proved: remove `{name}` from this file")
    return rows


def check_listed(wanted: list[str], path: Path, shown: str) -> list[str]:
    return [f"{shown}: `{name}` is not a required grammar rule" for name in listed(path) if name not in wanted]


def check_theorems(lean: str, path: Path, shown: str) -> list[str]:
    return [
        f"{shown}: required theorem `{name}` is missing from lean/Proofs"
        for name in listed(path)
        if re.search(rf"\btheorem {re.escape(name)}\b", lean) is None
    ]


def main() -> int:
    parser = argparse.ArgumentParser(description="Every grammar rule has a parse function and a proof.")
    parser.add_argument("--list", action="store_true")
    arguments = parser.parse_args()
    rules = required(read_rules(GRAMMAR / "python.gram"))
    if arguments.list:
        for rule in rules:
            print(f"{rule.section}\t{rule.name}\t{'memo' if rule.memo else ''}\t{rule.line}")
        return 0
    wanted = [rule.name for rule in rules]
    rust = sources(PARSER, ".rs")
    lean = sources(PROOFS, ".lean")
    functions = GRAMMAR / "pending_functions.txt"
    proofs = GRAMMAR / "pending_proofs.txt"
    theorems = GRAMMAR / "theorems.txt"
    rows = check_functions(wanted, rust, set(listed(functions)), str(functions.relative_to(ROOT)))
    rows += check_proofs(wanted, lean, set(listed(proofs)), str(proofs.relative_to(ROOT)))
    rows += check_listed(wanted, functions, str(functions.relative_to(ROOT)))
    rows += check_listed(wanted, proofs, str(proofs.relative_to(ROOT)))
    rows += check_theorems(lean, theorems, str(theorems.relative_to(ROOT)))
    for row in rows:
        print(row)
    return 1 if rows else 0


if __name__ == "__main__":
    sys.exit(main())
````

Create the pending lists and the list of required theorems:

```sh
python3 tools/check_grammar.py --list | cut -f2 > crates/seedbed_python/grammar/pending_functions.txt
python3 tools/check_grammar.py --list | cut -f2 > crates/seedbed_python/grammar/pending_proofs.txt
printf 'tokenize_total\ntokenize_well_formed\n' > crates/seedbed_python/grammar/theorems.txt
```

Prove it: `wc -l < crates/seedbed_python/grammar/pending_functions.txt` prints `199`, and
`python3 tools/check_grammar.py` prints nothing and exits 0.

What it checks: it reads the rules of `python.gram`, drops `invalid_*` rules, and keeps the ones
reachable from `file` (199 of them; `eval`, `interactive`, `func_type`, `statement_newline`,
`single_compound_stmt`, `type_expressions` and `expression_without_invalid` are not). For each it
looks for `fn parse_<rule>` in `crates/seedbed_python/src` and `theorem parse_<rule>_spec` in
`lean/Proofs`, and compares with the pending lists (convention D). Every name in `theorems.txt`
must be a theorem in `lean/Proofs`, so a top-level theorem cannot be deleted quietly.

#### Task 1.3: wire it into `make check`

Modify `Makefile`:

- Add `grammar` to `.PHONY` and to the `check:` prerequisites, after `core`.
- Add `PYTHON := python3.14` near the top, and use `$(PYTHON)` instead of `python3` in the
  `core` and `tokens` recipes.
- Add the target (recipe line starts with a tab):

```make
grammar:
	$(PYTHON) tools/check_grammar.py
```

Prove it: `make grammar` exits 0, and `make tokens` still prints `5 fixtures match python tokenize`
(now judged by Python 3.14).

#### Task 1.4: document it

Modify `AGENTS.md`:

- `## Commands`: add `make grammar` to what `make check` runs, with one sentence on the pending
  lists (convention D of this plan), and say that the oracle is `python3.14`.
- `### Tokens`: replace the bullet about soft keywords with: hard keywords are their own token
  kinds; the four soft keywords (`match`, `case`, `type`, `_`) are `Name` tokens that the parser
  recognises by their source text, as CPython does.
- `### Parser`: replace the two bullets about recursive descent and the precedence loop with: one
  `parse_<rule>` function per rule of `python.gram`, alternatives tried in grammar order, in the
  manner of CPython's generated parser; the parser is hand-written and proved rule by rule.
- `### Tree`: replace "Node types are generated from one declarative file, as ruff does with
  `ast.toml`" with: node types are generated from CPython's `Python.asdl`.

#### Task 1.5: commit

Commit `crates/seedbed_python/grammar`, `tools/check_grammar.py`, `Makefile`, `AGENTS.md` with
message `Vendor the CPython 3.14 grammar and check rule coverage`.

---

## Phase 1: spike, then a gate

This phase answers whether the approach works at all, on real rules, before 175 more are built on
it. It is real code that stays if the gate passes.

### Batch 2 (model: opus)

Scope: the spine of the grammar, 24 rules, each with only the alternatives needed to parse
arithmetic over names and integers and the `pass` statement. The other alternatives are written in
Phase 6. The tokenizer slice already in the repo is enough input (`pass` is a `Name` token here;
compare its text).

- `file` (line 89)
- `statements` (line 97)
- `statement` (line 99)
- `simple_stmts` (line 115)
- `simple_stmt` (line 121); memoised (`(memo)`)
- `star_expressions` (line 717)
- `star_expression` (line 723); memoised (`(memo)`)
- `expression` (line 706); memoised (`(memo)`)
- `disjunction` (line 743); memoised (`(memo)`)
- `conjunction` (line 750); memoised (`(memo)`)
- `inversion` (line 757); memoised (`(memo)`)
- `comparison` (line 764)
- `bitwise_or` (line 801); left-recursive
- `bitwise_xor` (line 805); left-recursive
- `bitwise_and` (line 809); left-recursive
- `shift_expr` (line 813); left-recursive
- `sum` (line 822); left-recursive
- `term` (line 827); left-recursive
- `factor` (line 836); memoised (`(memo)`)
- `power` (line 842)
- `await_primary` (line 851); memoised (`(memo)`)
- `primary` (line 855); left-recursive
- `atom` (line 874)
- `pass_stmt` (line 192)

#### Task 2.1: tree and parser foundations

Write `crates/seedbed_python/src/tree.rs` (a flat arena: `Tree`, `NodeId`, and only the node kinds
these rules build: `Module`, `Expr` statement, `Pass`, `BinOp`, `UnaryOp`, `Name`, `Constant`) and
`crates/seedbed_python/src/parser.rs` with the result type, the state (arena, memo table, depth)
and the helpers of convention A. Write the 24 functions in `parser/statement.rs` and
`parser/expression.rs`. Include memoisation on the `(memo)` rules and seed-growing left recursion
on `bitwise_or`, `bitwise_xor`, `bitwise_and`, `shift_expr`, `sum`, `term` and `primary`.

Test first, with unit tests in the parser module that render the tree as text for: `pass`, `x`,
`1 + 2 * 3`, `a - b - c` (left associative), `-x`, `2 ** 3 ** 2` (right associative), `a | b & c`,
an empty file, and three inputs that must be refused.

Prove it: `cargo test --locked -p seedbed_python --lib parser` passes, and
`cargo clippy --locked -p seedbed_python --all-targets -- -D warnings` and
`python3.14 tools/check_core.py` are clean.

#### Task 2.2: translation

Run `make translate`. Record: whether the 24 mutually recursive functions translate; the size of
the generated `mutual` block; the time `lake build` takes on the generated files; whether a loop
whose body calls its own enclosing function translates; any construct that had to change.

If Aeneas cannot translate a mutual group of this size, try, in this order: fewer functions per
group by merging thin wrapper rules into their only caller; an explicit work stack instead of
recursion for the expression ladder. Record what worked.

#### Task 2.3: specification

Write the first version of `lean/Spec/`:

- `lean/Spec/Peg.lean`: a datatype of PEG expressions (token, keyword, soft keyword, rule
  reference, sequence, ordered choice, optional, star, plus, gather, positive and negative
  lookahead, cut, forced token) and its meaning as a Lean function with a fuel argument, returning
  matched (a parse tree and the end position), no match, or hard failure. Left-recursive rules get
  CPython's seed-growing meaning. Memoisation has no meaning of its own: it must not change
  results.
- `lean/Spec/Grammar.lean`: the 24 rules, transcribed by hand for now (Phase 4 generates it).
- `lean/Spec/Actions.lean`: for each alternative implemented, the tree it builds, as a Lean
  function from the parse tree to a pure tree type.

Add `Spec` to `lean/lakefile.lean` and to the two `grep` lines of `make verify`.

#### Task 2.4: proofs

Prove `parse_<rule>_spec` (convention C) for all 24 rules, and a top-level theorem
`parse_file_correct` that says: for every token list produced by `tokenize`, `parse_file` returns,
and its answer is the specification's answer for rule `file`. Work out and write down the method
for proving a mutually recursive group (the measure, how the induction hypothesis reaches each
recursive call, how the memo invariant is carried).

Prove it: `make verify` passes. Remove the 24 names from `pending_functions.txt` only if every
alternative of the rule is written; otherwise leave them listed. Do the same for `pending_proofs.txt`.

Because the spine rules are only partly written, most of them stay pending after this batch. That
is expected.

#### Task 2.5: templates and measurements

Modify `AGENTS.md`:

- Add `## Parser template`: the exact signature, result type and helper list, and one complete
  rule function for each shape: plain alternatives, a repetition, a lookahead, a cut, a memoised
  rule, a left-recursive rule.
- Add `## Proof template`: one complete `parse_<rule>_spec` for each of the same shapes, and the
  method for mutually recursive groups.
- Extend `## Proof cost` with: Rust lines, generated Lean lines, hand-written Lean lines (spec and
  proofs separately), `make verify` cold and warm, and agent effort (tool calls) for the batch.

#### Task 2.6: commit

Commit the files of this batch with message `Parse and prove the spine of the grammar`.

### Gate for Vlad

Stop here and report `GATE` with: the measurements; the projected total for 199 rules (lines of
Lean, `make verify` time, number of batches); every obstacle Aeneas raised; and a recommendation.
The options to put to Vlad:

1. Continue as planned.
2. Continue, with a lighter proof for the bulk of the rules (totality and tree well-formedness
   for every rule, full agreement with the specification only for a chosen core), tightening later.
3. Stop and reconsider the design (a verified generic engine with the grammar as data).

---

## Phase 2: the whole tokenizer

Each feature batch is test first: unit tests in `lexer.rs`, and fixtures under
`crates/seedbed_python/resources/tokens/` (accepted) and `resources/tokens_reject/` (refused by
both) that `make tokens` compares with `python3.14`'s `tokenize`. A fixture must fail before the
feature is written. After each feature batch, `tokenize_total` and `tokenize_well_formed` must
still be proved: the same batch repairs them.

### Batch 3: Token kinds, all operators, hard keywords (model: opus)

Extend `TokenKind` to CPython's full set. Operators and delimiters, with these names:

`(` Lpar, `)` Rpar, `[` Lsqb, `]` Rsqb, `{` Lbrace, `}` Rbrace, `:` Colon, `,` Comma, `;` Semi,
`+` Plus, `-` Minus, `*` Star, `/` Slash, `|` Vbar, `&` Amper, `<` Less, `>` Greater, `=` Equal,
`.` Dot, `%` Percent, `==` EqEqual, `!=` NotEqual, `<=` LessEqual, `>=` GreaterEqual, `~` Tilde,
`^` Circumflex, `<<` LeftShift, `>>` RightShift, `**` DoubleStar, `+=` PlusEqual, `-=` MinEqual,
`*=` StarEqual, `/=` SlashEqual, `%=` PercentEqual, `&=` AmperEqual, `|=` VbarEqual,
`^=` CircumflexEqual, `<<=` LeftShiftEqual, `>>=` RightShiftEqual, `**=` DoubleStarEqual,
`//` DoubleSlash, `//=` DoubleSlashEqual, `@` At, `@=` AtEqual, `->` Rarrow, `...` Ellipsis,
`:=` ColonEqual, `!` Exclamation.

The longest operator wins. A lone `!` outside an f-string replacement field is an error. `<>` is
two tokens.

The 35 hard keywords get their own kinds, named `Kw` plus the capitalised word (`KwFalse`,
`KwNone`, `KwTrue`, `KwAnd`, `KwAs`, `KwAssert`, `KwAsync`, `KwAwait`, `KwBreak`, `KwClass`,
`KwContinue`, `KwDef`, `KwDel`, `KwElif`, `KwElse`, `KwExcept`, `KwFinally`, `KwFor`, `KwFrom`,
`KwGlobal`, `KwIf`, `KwImport`, `KwIn`, `KwIs`, `KwLambda`, `KwNonlocal`, `KwNot`, `KwOr`,
`KwPass`, `KwRaise`, `KwReturn`, `KwTry`, `KwWhile`, `KwWith`, `KwYield`). A name is looked up
after it is scanned, with a `match` on its length and bytes in `lexer/keywords.rs`. Soft keywords
stay `Name`.

Add kinds with no lexing yet: `String`, `FstringStart`, `FstringMiddle`, `FstringEnd`,
`TstringStart`, `TstringMiddle`, `TstringEnd`.

Update `tools/diff_tokens.py`: map CPython's exact operator types (`token.EXACT_TOKEN_TYPES`) to
the names above, map a `NAME` whose text is a hard keyword (`keyword.kwlist`) to its `Kw` kind,
and map the f-string and t-string token types. Update the Phase 1 parser to match `KwPass` by kind.

#### Task 3.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 3.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 3.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 3.4: commit

Commit the files of this batch with message `Tokenize token kinds, all operators, hard keywords`.

### Batch 4: Numbers (model: opus)

Integers in base 10, 2 (`0b`), 8 (`0o`) and 16 (`0x`), with single underscores between digits and
after the base prefix; no leading zeros in a non-zero decimal integer (`00` and `0_0` are fine,
`012` is an error); floats (`1.`, `.5`, `1.5e-3`, `1e10`); imaginary (`1j`, `1.5J`). After a
number, a name character or a digit that does not continue it is an error (`1abc`, `0x1g`), except
that a hard keyword may follow directly (`1if x else 2`), as CPython allows. `.` followed by a
digit starts a number; `...` is `Ellipsis`. Reference: `lexical_analysis.rst` sections `integers`,
`floating`, `imaginary`, and `verify_end_of_number` in CPython's `Parser/lexer/lexer.c`.

#### Task 4.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 4.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 4.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 4.4: commit

Commit the files of this batch with message `Tokenize numbers`.

### Batch 5: Names outside ASCII (model: opus)

A name starts with a character of `XID_Start` or `_` and continues with `XID_Continue`
characters. Decode UTF-8 by hand over the bytes; invalid UTF-8 is an error. The character classes
come from generated tables: write `tools/gen_xid.py`, which asks Python 3.14 itself
(`str.isidentifier` on `ch` and on `"a" + ch` for every code point) and writes sorted, merged
code point ranges to `crates/seedbed_python/src/lexer/xid.rs` as `const` arrays searched by binary
search. Add a `make generate` target that runs it and make `make check` fail if the generated file
is stale (`git diff --exit-code` after generating). If Aeneas cannot translate or Lean cannot
elaborate tables of this size, split them into several smaller constants and report it. The
tokenizer does not normalise names (NFKC); that is recorded as out of scope below.

#### Task 5.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 5.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 5.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 5.4: commit

Commit the files of this batch with message `Tokenize names outside ascii`.

### Batch 6: String and bytes literals (model: opus)

Prefixes `r`, `u`, `b`, `br`, `rb` in any letter case (`u` combines with nothing); quotes `'`, `"`,
`'''`, `"""`. One `String` token per literal, covering prefix and quotes. The tokenizer does not
decode escapes; it only needs to know that a backslash hides the next character, including in raw
strings. A single-quoted string may not contain a raw line end unless it follows a backslash. An
unterminated string is an error at the opening quote. A bytes literal may hold only ASCII bytes.

#### Task 6.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 6.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 6.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 6.4: commit

Commit the files of this batch with message `Tokenize string and bytes literals`.

### Batch 7: f-strings and t-strings (model: opus)

PEP 701 and PEP 750. Prefixes `f`, `fr`, `rf`, `t`, `tr`, `rt` in any letter case. A literal becomes
`FstringStart` (prefix and opening quote), then `FstringMiddle` tokens for literal text,
`Lbrace`, the ordinary tokens of the expression, optionally `Exclamation` and a `Name`
(conversion), optionally `Colon` and the format specification (`FstringMiddle` text, with nested
replacement fields), `Rbrace`, and finally `FstringEnd`. The same with `Tstring*` kinds for
t-strings. `{{` and `}}` are literal text. `=` before `!`, `:` or `}` is an `Equal` token (debug
form). Inside a replacement field the expression may contain the enclosing quote character,
strings, nested f-strings, newlines and, in multi-line fields, comments. Keep a stack of string
contexts (quote kind, raw or not, bracket depth at entry, whether inside a format specification);
at most 150 levels. Check token ranges against CPython's for every fixture: CPython reports
`FSTRING_MIDDLE` ranges after un-doubling braces, so compare the source ranges CPython reports and
note any place they cannot be made to agree.

#### Task 7.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 7.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 7.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 7.4: commit

Commit the files of this batch with message `Tokenize f-strings and t-strings`.

### Batch 8: Line structure in full (model: opus)

Tabs in indentation: a tab advances the column to the next multiple of 8; keep a second column
count where a tab counts as 1, and report an error when the two disagree about whether a line is
deeper, shallower or level with the stack (CPython's `TabError`). A form feed resets both columns.
Tabs and form feeds are also whitespace between tokens. Backslash followed by a line end joins
lines, also inside leading whitespace; a backslash followed by anything else is an error. At most
100 indentation levels and 200 open brackets. A closing bracket must match the kind of the last
open one. At the end of input: a last line holding only a comment gets a `NonLogicalNewline`, as
CPython emits one. Change `GapsAreSpaces` in the specification to allow exactly space, tab, form
feed, and backslash followed by a line end.

#### Task 8.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 8.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 8.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 8.4: commit

Commit the files of this batch with message `Tokenize line structure in full`.

### Batch 9: Source text rules (model: opus)

A UTF-8 byte order mark at the start is skipped. A NUL byte is an error. An encoding declaration
(`coding[=:]\s*([-\w.]+)` in a comment on line 1, or on line 2 if line 1 is blank or a comment)
naming anything other than UTF-8 (`utf-8`, `utf8`, in any case and with `_` for `-`) is an error:
seedbed reads UTF-8 only. Non-ASCII bytes outside names, strings and comments are an error, and
all source text must be valid UTF-8.

#### Task 9.1: fixtures and unit tests that fail

Add at least 6 accepted fixtures and 4 refused ones for this feature, and unit tests naming each
edge case in the text above. Run `make tokens` and
`cargo test --locked -p seedbed_python --lib lexer`: both must fail on the new cases.

#### Task 9.2: implement

Write the feature in the tokenizer, inside the rules of `AGENTS.md`. Run the two commands again:
both pass.

#### Task 9.3: repair the proofs

Run `make verify`. Extend `lean/Proofs` until `tokenize_total` and `tokenize_well_formed` are
proved again, with unchanged statements except where this batch's text says the specification
changes.

#### Task 9.4: commit

Commit the files of this batch with message `Tokenize source text rules`.

### Batch 10: the standard library as a test (model: opus)

#### Task 10.1: corpus runner

Write `tools/corpus_tokens.py`: for every `.py` file under Python 3.14's standard library
(`sysconfig.get_path("stdlib")`), compare seedbed's tokens with `tokenize`'s, as `diff_tokens.py`
does. A file `tokenize` refuses must be refused by seedbed. Print one line per differing file and a
final count. Add `corpus-tokens` to the `Makefile` (not part of `make check`; it is slow).

Run `make corpus-tokens`: expect differences.

#### Task 10.2: close every difference

Fix the tokenizer until `make corpus-tokens` reports none, adding a fixture and a unit test for
each cause, and keeping `make verify` green.

#### Task 10.3: commit

Commit with message `Match CPython's tokens on the standard library`. Record the file count and
the run time in `AGENTS.md` under `## Testing`.

### The lexical specification

`WellFormed` says the tokens cover the source. It does not say they are the right tokens. These
batches write Python's lexical rules as Lean definitions in `lean/Spec/Lexical/`, following
`Doc/reference/lexical_analysis.rst` of CPython 3.14 section by section, and prove the tokenizer
equal to them. The specification is written as short definitions a reader can check against the
reference, not as a copy of the Rust.

### Batch 11: lexical specification for names, keywords, numbers and operators (model: opus)

#### Task 11.1: specification

In `lean/Spec/Lexical/`, define the token at a position when it is a name, keyword, number or operator, each definition next to the name of the section of
`lexical_analysis.rst` it transcribes (as the definition's name, not a comment).

#### Task 11.2: proof

Prove, in `lean/Proofs/Lexical/`, that `tokenize` produces exactly what the specification gives
for this part. When all three batches are done the top-level theorem is
`tokenize_correct : tokenize source ⦃ r => r = Spec.Lexical.tokens source ⦄` under the size
hypothesis of `tokenize_total`, covering the error case too.

Prove it: `make verify` passes.

#### Task 11.3: commit

Commit with message `Prove the tokenizer against the lexical rules for names, keywords, numbers and operators`. In the last of
the three batches, add `tokenize_correct` to `crates/seedbed_python/grammar/theorems.txt`.

### Batch 12: lexical specification for strings, f-strings and t-strings (model: opus)

#### Task 12.1: specification

In `lean/Spec/Lexical/`, define string literals and the f-string and t-string token sequences, each definition next to the name of the section of
`lexical_analysis.rst` it transcribes (as the definition's name, not a comment).

#### Task 12.2: proof

Prove, in `lean/Proofs/Lexical/`, that `tokenize` produces exactly what the specification gives
for this part. When all three batches are done the top-level theorem is
`tokenize_correct : tokenize source ⦃ r => r = Spec.Lexical.tokens source ⦄` under the size
hypothesis of `tokenize_total`, covering the error case too.

Prove it: `make verify` passes.

#### Task 12.3: commit

Commit with message `Prove the tokenizer against the lexical rules for strings, f-strings and t-strings`. In the last of
the three batches, add `tokenize_correct` to `crates/seedbed_python/grammar/theorems.txt`.

### Batch 13: lexical specification for line structure (model: opus)

#### Task 13.1: specification

In `lean/Spec/Lexical/`, define logical lines, `Newline` against `NonLogicalNewline`, `Indent` and `Dedent`, line joining, and the end of input, each definition next to the name of the section of
`lexical_analysis.rst` it transcribes (as the definition's name, not a comment).

#### Task 13.2: proof

Prove, in `lean/Proofs/Lexical/`, that `tokenize` produces exactly what the specification gives
for this part. When all three batches are done the top-level theorem is
`tokenize_correct : tokenize source ⦃ r => r = Spec.Lexical.tokens source ⦄` under the size
hypothesis of `tokenize_total`, covering the error case too.

Prove it: `make verify` passes.

#### Task 13.3: commit

Commit with message `Prove the tokenizer against the lexical rules for line structure`. In the last of
the three batches, add `tokenize_correct` to `crates/seedbed_python/grammar/theorems.txt`.

---

## Phase 3: the tree and its oracle

### Batch 14: tree types generated from `Python.asdl` (model: opus)

#### Task 14.1: generator

Write `tools/gen_tree.py`. It reads `crates/seedbed_python/grammar/Python.asdl` and writes
`crates/seedbed_python/src/tree.rs`: one node kind per constructor of every sum type and one per
product type (106 constructors and 7 products in 3.14), each with the fields the ASDL gives.
Field types: a child node is a `NodeId`; `expr*` and the other sequences are a `NodeList` (start
and length into one shared list of `NodeId`); `expr?` is an `Option<NodeId>`; `identifier` is a
`TextRange` of the name in the source; `constant` and `string` are a `TextRange` of the literal
plus a small enum of its kind (int, float, complex, str, bytes, true, false, none, ellipsis);
`int` is a `u32`; the enumerations `expr_context`, `boolop`, `operator`, `unaryop`, `cmpop` are
plain enums. Every node kind that has position attributes in the ASDL carries a `TextRange`. The
arena is `Tree { nodes: Vec<Node>, lists: Vec<NodeId> }` with `push` functions that return ids.

Keep the node kinds Phase 1 wrote working; the generated file replaces the hand-written one.

Add the generator to `make generate`, so `make check` fails when `tree.rs` is stale.

Prove it: `make generate && git diff --exit-code crates/seedbed_python/src/tree.rs` after a second
run, `cargo test --locked -p seedbed_python`, and `make verify` (the Phase 1 proofs still hold).

#### Task 14.2: commit

Commit with message `Generate the tree types from Python.asdl`.

### Batch 15: comparing trees with `ast.parse` (model: opus)

#### Task 15.1: fixtures that fail

Add `crates/seedbed_python/resources/ast/spine/` with fixtures for what Phase 1 parses, and
`resources/reject/spine/` with three files both parsers must refuse. Nothing can run them yet.

#### Task 15.2: the dump and the comparison

Write `crates/seedbed_python/examples/tree.rs`: parse the file given as argument and print the
tree, one node per line, indented by depth: field name, node kind, and `start..end` byte range
when the kind has a position; names as their text; constants as their kind and range; enum values
by name. Exit 1 with the error offset when the file is refused.

Write `tools/diff_ast.py`: for every file under `resources/ast` (or only the ones whose path
starts with the `--only` argument), produce the same lines from `ast.parse` (converting line and
column to byte offsets, and taking a constant's kind from its value's type), run the example, and
print the first differing line per file. For files under `resources/reject`, check that
`ast.parse` raises `SyntaxError` and the example exits 1; a file `ast.parse` accepts is a wrong
fixture. Exit 1 on any difference.

Add to the `Makefile`:

```make
ast:
	cargo build --quiet --locked --package seedbed_python --example tree
	$(PYTHON) tools/diff_ast.py $(if $(ONLY),--only $(ONLY))
```

and add `ast` to `make check`.

Prove it: `make ast` reports every `spine` fixture matching.

#### Task 15.3: document and commit

Add `make ast` to `AGENTS.md` (`## Commands` and `## Testing`), with the fixture layout of
convention B. Commit with message `Compare trees with CPython's ast on fixtures`.

---

## Phase 4: the specification, complete

### Batch 16: the grammar in Lean, generated (model: opus)

#### Task 16.1: generator

Write `tools/gen_lean_grammar.py`. It reads `python.gram` with the same rule reader as
`tools/check_grammar.py` (import it), parses each alternative of the 199 required rules into the
PEG datatype of `lean/Spec/Peg.lean`, drops actions and `invalid_*` alternatives, and writes
`lean/Spec/Grammar.lean`: a rule name type with one constructor per rule, and the function from
rule name to expression, with the `memo` flag and the left-recursion leaders.
Extend `Peg.lean` if the full grammar uses a construct the spike did not need.

Add it to `make generate`. The generated file is committed and checked for staleness.

Prove it: the 24 spine rules in the generated file agree with the hand transcription from Phase 1
(replace the hand version and keep `make verify` green).

#### Task 16.2: well-formedness

Prove in `lean/Proofs/Grammar.lean` that the meaning function terminates on this grammar without
running out of fuel for a bound stated in terms of the token count and the number of rules, so
"out of fuel" never decides a result. Add the theorem's name to `theorems.txt`.

#### Task 16.3: commit

Commit with message `Generate the Lean transcription of python.gram`.

---

## Phase 5: a stub for every rule

### Batch 17 (model: sonnet)

After this batch every rule function exists, so any rule can call any other, and each later batch
only replaces stub bodies.

#### Task 17.1: stubs

For every rule still in `pending_functions.txt` that has no function yet, add a stub in the file
below, with the signature from `## Parser template` in `AGENTS.md` and the body `not_yet(...)`,
where `not_yet` is one helper in `parser.rs` that returns "no match" and takes whatever arguments
it needs to leave the state unchanged. Rules Phase 1 already wrote keep their code.

- `parser/argument.rs`: `arguments`, `args`, `kwargs`, `starred_expression`, `kwarg_or_starred`, `kwarg_or_double_starred`
- `parser/compound.rs`: `compound_stmt`, `block`, `decorators`, `if_stmt`, `elif_stmt`, `else_block`, `while_stmt`, `for_stmt`, `with_stmt`, `with_item`, `try_stmt`, `except_block`, `except_star_block`, `finally_block`
- `parser/comprehension.rs`: `for_if_clauses`, `for_if_clause`, `listcomp`, `setcomp`, `genexp`, `dictcomp`
- `parser/definition.rs`: `function_def`, `function_def_raw`, `func_type_comment`, `class_def`, `class_def_raw`
- `parser/display.rs`: `group`, `tuple`, `list`, `set`, `slices`, `slice`, `dict`, `double_starred_kvpairs`, `double_starred_kvpair`, `kvpair`
- `parser/expression.rs`: `compare_op_bitwise_or_pair`, `eq_bitwise_or`, `noteq_bitwise_or`, `lte_bitwise_or`, `lt_bitwise_or`, `gte_bitwise_or`, `gt_bitwise_or`, `notin_bitwise_or`, `in_bitwise_or`, `isnot_bitwise_or`, `is_bitwise_or`, `expressions`, `yield_expr`, `star_named_expressions`, `star_named_expression`, `assignment_expression`, `named_expression`
- `parser/import.rs`: `import_name`, `import_from`, `import_from_targets`, `import_from_as_names`, `import_from_as_name`, `dotted_as_names`, `dotted_as_name`, `dotted_name`
- `parser/lambda.rs`: `lambdef`, `lambda_params`, `lambda_parameters`, `lambda_slash_no_default`, `lambda_slash_with_default`, `lambda_star_etc`, `lambda_kwds`, `lambda_param_no_default`, `lambda_param_with_default`, `lambda_param_maybe_default`, `lambda_param`
- `parser/parameter.rs`: `params`, `parameters`, `slash_no_default`, `slash_with_default`, `star_etc`, `kwds`, `param_no_default`, `param_no_default_star_annotation`, `param_with_default`, `param_maybe_default`, `param`, `param_star_annotation`, `annotation`, `star_annotation`, `default`
- `parser/pattern.rs`: `match_stmt`, `subject_expr`, `case_block`, `guard`, `patterns`, `pattern`, `as_pattern`, `or_pattern`, `closed_pattern`, `literal_pattern`, `literal_expr`, `complex_number`, `signed_number`, `signed_real_number`, `real_number`, `imaginary_number`, `capture_pattern`, `pattern_capture_target`, `wildcard_pattern`, `value_pattern`, `attr`, `name_or_attr`, `group_pattern`, `sequence_pattern`, `open_sequence_pattern`, `maybe_sequence_pattern`, `maybe_star_pattern`, `star_pattern`, `mapping_pattern`, `items_pattern`, `key_value_pattern`, `double_star_pattern`, `class_pattern`, `positional_patterns`, `keyword_patterns`, `keyword_pattern`
- `parser/statement.rs`: `assignment`, `annotated_rhs`, `augassign`, `return_stmt`, `raise_stmt`, `break_stmt`, `continue_stmt`, `global_stmt`, `nonlocal_stmt`, `del_stmt`, `yield_stmt`, `assert_stmt`, `import_stmt`
- `parser/string.rs`: `string`, `strings`, `fstring`, `fstring_middle`, `fstring_replacement_field`, `fstring_conversion`, `fstring_full_format_spec`, `fstring_format_spec`, `tstring`, `tstring_middle`, `tstring_replacement_field`, `tstring_full_format_spec`, `tstring_format_spec`, `tstring_format_spec_replacement_field`
- `parser/target.rs`: `star_targets`, `star_targets_list_seq`, `star_targets_tuple_seq`, `star_target`, `target_with_star_atom`, `star_atom`, `single_target`, `single_subscript_attribute_target`, `t_primary`, `t_lookahead`, `del_targets`, `del_target`, `del_t_atom`
- `parser/type_param.rs`: `type_alias`, `type_params`, `type_param_seq`, `type_param`, `type_param_bound`, `type_param_default`, `type_param_starred_default`

`parser/statement.rs` and `parser/expression.rs` also hold the spine rules from Phase 1. Add
`parser/action.rs` (empty of functions for now) for the ported `_PyPegen_*` helpers.

Prove it: `cargo build --locked -p seedbed_python`, `make grammar` (every stub is pending, every
pending rule has a function), `make ast` (spine fixtures still match), `make verify`.

If `make verify` becomes slow or fails because the mutual group is now 199 functions, stop and
report: the stubs may need to stay out of the translation (Charon `--exclude`) until written.

#### Task 17.2: commit

Commit with message `Add a stub for every grammar rule`.

---

## Phase 6: the rules

Each group is two batches: the functions (convention A, test first by convention B), then the
actions in Lean and the proofs (convention C). Groups are ordered so that the fixtures of a group
need only rules already written.

The first group finishes the spine: the alternatives Phase 1 left out.

### Batch 18: finish the spine (model: sonnet)

Write every remaining alternative of these 24 rules. An alternative that calls a rule which is
still a stub is written anyway; its fixture is added in the batch that writes that rule.

#### Task 18.1: `parse_file` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 89):

````text
file[mod_ty]: a=[statements] ENDMARKER { _PyPegen_make_module(p, a) }
````

Notes: action helpers: `_PyPegen_make_module`.

#### Task 18.2: `parse_statements` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 97):

````text
statements[asdl_stmt_seq*]: a=statement+ { (asdl_stmt_seq*)_PyPegen_seq_flatten(p, a) }
````

Notes: action helpers: `_PyPegen_seq_flatten`.

#### Task 18.3: `parse_statement` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 99):

````text
statement[asdl_stmt_seq*]:
    | a=compound_stmt { _PyPegen_register_stmts(p ,
                           (asdl_stmt_seq*)_PyPegen_singleton_seq(p, a)
                        ) }
    | a[asdl_stmt_seq*]=simple_stmts { a }
````

Notes: action helpers: `_PyPegen_register_stmts`, `_PyPegen_singleton_seq`.

#### Task 18.4: `parse_simple_stmts` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 115):

````text
simple_stmts[asdl_stmt_seq*]:
    | a=simple_stmt !';' NEWLINE { (asdl_stmt_seq*)_PyPegen_singleton_seq(p, a) } # Not needed, there for speedup
    | a[asdl_stmt_seq*]=';'.simple_stmt+ [';'] NEWLINE { a }
````

Notes: action helpers: `_PyPegen_singleton_seq`.

#### Task 18.5: `parse_simple_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 121):

````text
simple_stmt[stmt_ty] (memo):
    | assignment
    | &"type" type_alias
    | e=star_expressions { _PyAST_Expr(e, EXTRA) }
    | &'return' return_stmt
    | &('import' | 'from') import_stmt
    | &'raise' raise_stmt
    | &'pass' pass_stmt
    | &'del' del_stmt
    | &'yield' yield_stmt
    | &'assert' assert_stmt
    | &'break' break_stmt
    | &'continue' continue_stmt
    | &'global' global_stmt
    | &'nonlocal' nonlocal_stmt
````

Notes: memoised (`(memo)`).

#### Task 18.6: `parse_star_expressions` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 717):

````text
star_expressions[expr_ty]:
    | a=star_expression b=(',' c=star_expression { c })+ [','] {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)), Load, EXTRA) }
    | a=star_expression ',' { _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_singleton_seq(p, a)), Load, EXTRA) }
    | star_expression
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`, `_PyPegen_singleton_seq`.

#### Task 18.7: `parse_star_expression` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 723):

````text
star_expression[expr_ty] (memo):
    | '*' a=bitwise_or { _PyAST_Starred(a, Load, EXTRA) }
    | expression
````

Notes: memoised (`(memo)`).

#### Task 18.8: `parse_expression` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 706):

````text
expression[expr_ty] (memo):
    | invalid_expression
    | invalid_legacy_expression
    | a=disjunction 'if' b=disjunction 'else' c=expression { _PyAST_IfExp(b, a, c, EXTRA) }
    | disjunction
    | lambdef
````

Notes: memoised (`(memo)`); skip every `invalid_*` alternative.

#### Task 18.9: `parse_disjunction` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 743):

````text
disjunction[expr_ty] (memo):
    | a=conjunction b=('or' c=conjunction { c })+ { _PyAST_BoolOp(
        Or,
        CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)),
        EXTRA) }
    | conjunction
````

Notes: memoised (`(memo)`); action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 18.10: `parse_conjunction` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 750):

````text
conjunction[expr_ty] (memo):
    | a=inversion b=('and' c=inversion { c })+ { _PyAST_BoolOp(
        And,
        CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)),
        EXTRA) }
    | inversion
````

Notes: memoised (`(memo)`); action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 18.11: `parse_inversion` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 757):

````text
inversion[expr_ty] (memo):
    | 'not' a=inversion { _PyAST_UnaryOp(Not, a, EXTRA) }
    | comparison
````

Notes: memoised (`(memo)`).

#### Task 18.12: `parse_comparison` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 764):

````text
comparison[expr_ty]:
    | a=bitwise_or b=compare_op_bitwise_or_pair+ {
        _PyAST_Compare(
            a,
            CHECK(asdl_int_seq*, _PyPegen_get_cmpops(p, b)),
            CHECK(asdl_expr_seq*, _PyPegen_get_exprs(p, b)),
            EXTRA) }
    | bitwise_or
````

Notes: action helpers: `_PyPegen_get_cmpops`, `_PyPegen_get_exprs`.

#### Task 18.13: `parse_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 801):

````text
bitwise_or[expr_ty]:
    | a=bitwise_or '|' b=bitwise_xor { _PyAST_BinOp(a, BitOr, b, EXTRA) }
    | bitwise_xor
````

Notes: left-recursive.

#### Task 18.14: `parse_bitwise_xor` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 805):

````text
bitwise_xor[expr_ty]:
    | a=bitwise_xor '^' b=bitwise_and { _PyAST_BinOp(a, BitXor, b, EXTRA) }
    | bitwise_and
````

Notes: left-recursive.

#### Task 18.15: `parse_bitwise_and` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 809):

````text
bitwise_and[expr_ty]:
    | a=bitwise_and '&' b=shift_expr { _PyAST_BinOp(a, BitAnd, b, EXTRA) }
    | shift_expr
````

Notes: left-recursive.

#### Task 18.16: `parse_shift_expr` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 813):

````text
shift_expr[expr_ty]:
    | a=shift_expr '<<' b=sum { _PyAST_BinOp(a, LShift, b, EXTRA) }
    | a=shift_expr '>>' b=sum { _PyAST_BinOp(a, RShift, b, EXTRA) }
    | invalid_arithmetic
    | sum
````

Notes: left-recursive; skip every `invalid_*` alternative.

#### Task 18.17: `parse_sum` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 822):

````text
sum[expr_ty]:
    | a=sum '+' b=term { _PyAST_BinOp(a, Add, b, EXTRA) }
    | a=sum '-' b=term { _PyAST_BinOp(a, Sub, b, EXTRA) }
    | term
````

Notes: left-recursive.

#### Task 18.18: `parse_term` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 827):

````text
term[expr_ty]:
    | a=term '*' b=factor { _PyAST_BinOp(a, Mult, b, EXTRA) }
    | a=term '/' b=factor { _PyAST_BinOp(a, Div, b, EXTRA) }
    | a=term '//' b=factor { _PyAST_BinOp(a, FloorDiv, b, EXTRA) }
    | a=term '%' b=factor { _PyAST_BinOp(a, Mod, b, EXTRA) }
    | a=term '@' b=factor { CHECK_VERSION(expr_ty, 5, "The '@' operator is", _PyAST_BinOp(a, MatMult, b, EXTRA)) }
    | invalid_factor
    | factor
````

Notes: left-recursive; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 18.19: `parse_factor` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 836):

````text
factor[expr_ty] (memo):
    | '+' a=factor { _PyAST_UnaryOp(UAdd, a, EXTRA) }
    | '-' a=factor { _PyAST_UnaryOp(USub, a, EXTRA) }
    | '~' a=factor { _PyAST_UnaryOp(Invert, a, EXTRA) }
    | power
````

Notes: memoised (`(memo)`).

#### Task 18.20: `parse_power` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 842):

````text
power[expr_ty]:
    | a=await_primary '**' b=factor { _PyAST_BinOp(a, Pow, b, EXTRA) }
    | await_primary
````

#### Task 18.21: `parse_await_primary` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 851):

````text
await_primary[expr_ty] (memo):
    | 'await' a=primary { CHECK_VERSION(expr_ty, 5, "Await expressions are", _PyAST_Await(a, EXTRA)) }
    | primary
````

Notes: memoised (`(memo)`); `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 18.22: `parse_primary` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 855):

````text
primary[expr_ty]:
    | a=primary '.' b=NAME { _PyAST_Attribute(a, b->v.Name.id, Load, EXTRA) }
    | a=primary b=genexp { _PyAST_Call(a, CHECK(asdl_expr_seq*, (asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, EXTRA) }
    | a=primary '(' b=[arguments] ')' {
        _PyAST_Call(a,
                 (b) ? ((expr_ty) b)->v.Call.args : NULL,
                 (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                 EXTRA) }
    | a=primary '[' b=slices ']' { _PyAST_Subscript(a, b, Load, EXTRA) }
    | atom
````

Notes: left-recursive; action helpers: `_PyPegen_singleton_seq`.

#### Task 18.23: `parse_atom` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 874):

````text
atom[expr_ty]:
    | NAME
    | 'True' { _PyAST_Constant(Py_True, NULL, EXTRA) }
    | 'False' { _PyAST_Constant(Py_False, NULL, EXTRA) }
    | 'None' { _PyAST_Constant(Py_None, NULL, EXTRA) }
    | &(STRING|FSTRING_START|TSTRING_START) strings
    | NUMBER
    | &'(' (tuple | group | genexp)
    | &'[' (list | listcomp)
    | &'{' (dict | set | dictcomp | setcomp)
    | '...' { _PyAST_Constant(Py_Ellipsis, NULL, EXTRA) }
````

#### Task 18.24: `parse_pass_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 192):

````text
pass_stmt[stmt_ty]:
    | 'pass' { _PyAST_Pass(EXTRA) }
````

#### Task 18.25: commit

Run `cargo fmt --all`. Commit with message `Finish the spine rules`.

### Batch 19: prove the spine (model: opus)

#### Task 19.1: actions

In `lean/Spec/Actions/Spine.lean`, write the tree each alternative of these rules builds,
transcribing the action in braces from `python.gram`.

#### Task 19.2: theorems

Prove `parse_<rule>_spec` for: `file`, `statements`, `statement`, `simple_stmts`, `simple_stmt`, `star_expressions`, `star_expression`, `expression`, `disjunction`, `conjunction`, `inversion`, `comparison`, `bitwise_or`, `bitwise_xor`, `bitwise_and`, `shift_expr`, `sum`, `term`, `factor`, `power`, `await_primary`, `primary`, `atom`, `pass_stmt`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 19.3: commit

Commit with message `Prove the spine rules`.

### Batch 20: rules of group `comparison` (model: sonnet)

Fixture group name: `comparison`. Follow convention B for each task.

#### Task 20.1: `parse_compare_op_bitwise_or_pair` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 773):

````text
compare_op_bitwise_or_pair[CmpopExprPair*]:
    | eq_bitwise_or
    | noteq_bitwise_or
    | lte_bitwise_or
    | invalid_noteq
    | lt_bitwise_or
    | gte_bitwise_or
    | gt_bitwise_or
    | notin_bitwise_or
    | in_bitwise_or
    | isnot_bitwise_or
    | is_bitwise_or
````

Notes: skip every `invalid_*` alternative.

#### Task 20.2: `parse_eq_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 786):

````text
eq_bitwise_or[CmpopExprPair*]: '==' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, Eq, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.3: `parse_noteq_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 787):

````text
noteq_bitwise_or[CmpopExprPair*]:
    | (tok='!=' { _PyPegen_check_barry_as_flufl(p, tok) ? NULL : tok}) a=bitwise_or {_PyPegen_cmpop_expr_pair(p, NotEq, a) }
````

Notes: action helpers: `_PyPegen_check_barry_as_flufl`, `_PyPegen_cmpop_expr_pair`.

#### Task 20.4: `parse_lte_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 789):

````text
lte_bitwise_or[CmpopExprPair*]: '<=' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, LtE, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.5: `parse_lt_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 790):

````text
lt_bitwise_or[CmpopExprPair*]: '<' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, Lt, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.6: `parse_gte_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 791):

````text
gte_bitwise_or[CmpopExprPair*]: '>=' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, GtE, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.7: `parse_gt_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 792):

````text
gt_bitwise_or[CmpopExprPair*]: '>' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, Gt, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.8: `parse_notin_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 793):

````text
notin_bitwise_or[CmpopExprPair*]: 'not' 'in' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, NotIn, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.9: `parse_in_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 794):

````text
in_bitwise_or[CmpopExprPair*]: 'in' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, In, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.10: `parse_isnot_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 795):

````text
isnot_bitwise_or[CmpopExprPair*]: 'is' 'not' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, IsNot, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.11: `parse_is_bitwise_or` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 796):

````text
is_bitwise_or[CmpopExprPair*]: 'is' a=bitwise_or { _PyPegen_cmpop_expr_pair(p, Is, a) }
````

Notes: action helpers: `_PyPegen_cmpop_expr_pair`.

#### Task 20.12: commit

Run `cargo fmt --all`. Commit with message `Parse the comparison rules`.

### Batch 21: prove group `comparison` (model: opus)

#### Task 21.1: actions

In `lean/Spec/Actions/Comparison.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 21.2: theorems

Prove `parse_<rule>_spec` for: `compare_op_bitwise_or_pair`, `eq_bitwise_or`, `noteq_bitwise_or`, `lte_bitwise_or`, `lt_bitwise_or`, `gte_bitwise_or`, `gt_bitwise_or`, `notin_bitwise_or`, `in_bitwise_or`, `isnot_bitwise_or`, `is_bitwise_or`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 21.3: commit

Commit with message `Prove the comparison rules`.

### Batch 22: rules of group `named` (model: sonnet)

Fixture group name: `named`. Follow convention B for each task.

#### Task 22.1: `parse_expressions` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 700):

````text
expressions[expr_ty]:
    | a=expression b=(',' c=expression { c })+ [','] {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)), Load, EXTRA) }
    | a=expression ',' { _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_singleton_seq(p, a)), Load, EXTRA) }
    | expression
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`, `_PyPegen_singleton_seq`.

#### Task 22.2: `parse_yield_expr` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 713):

````text
yield_expr[expr_ty]:
    | 'yield' 'from' a=expression { _PyAST_YieldFrom(a, EXTRA) }
    | 'yield' a=[star_expressions] { _PyAST_Yield(a, EXTRA) }
````

#### Task 22.3: `parse_star_named_expressions` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 727):

````text
star_named_expressions[asdl_expr_seq*]: a[asdl_expr_seq*]=','.star_named_expression+ [','] { a }
````

#### Task 22.4: `parse_star_named_expression` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 729):

````text
star_named_expression[expr_ty]:
    | '*' a=bitwise_or { _PyAST_Starred(a, Load, EXTRA) }
    | named_expression
````

#### Task 22.5: `parse_assignment_expression` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 733):

````text
assignment_expression[expr_ty]:
    | a=NAME ':=' ~ b=expression {
        CHECK_VERSION(expr_ty, 8, "Assignment expressions are",
        _PyAST_NamedExpr(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), b, EXTRA)) }
````

Notes: has a cut `~`; action helpers: `_PyPegen_set_expr_context`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 22.6: `parse_named_expression` in `crates/seedbed_python/src/parser/expression.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 738):

````text
named_expression[expr_ty]:
    | assignment_expression
    | invalid_named_expression
    | expression !':='
````

Notes: skip every `invalid_*` alternative.

#### Task 22.7: commit

Run `cargo fmt --all`. Commit with message `Parse the named rules`.

### Batch 23: prove group `named` (model: opus)

#### Task 23.1: actions

In `lean/Spec/Actions/Named.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 23.2: theorems

Prove `parse_<rule>_spec` for: `expressions`, `yield_expr`, `star_named_expressions`, `star_named_expression`, `assignment_expression`, `named_expression`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 23.3: commit

Commit with message `Prove the named rules`.

### Batch 24: rules of group `display` (model: sonnet)

Fixture group name: `display`. Follow convention B for each task.

#### Task 24.1: `parse_group` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 886):

````text
group[expr_ty]:
    | '(' a=(yield_expr | named_expression) ')' { a }
    | invalid_group
````

Notes: skip every `invalid_*` alternative.

#### Task 24.2: `parse_tuple` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 999):

````text
tuple[expr_ty]:
    | '(' a=[y=star_named_expression ',' z=[star_named_expressions] { _PyPegen_seq_insert_in_front(p, y, z) } ] ')' {
        _PyAST_Tuple(a, Load, EXTRA) }
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 24.3: `parse_list` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 996):

````text
list[expr_ty]:
    | '[' a=[star_named_expressions] ']' { _PyAST_List(a, Load, EXTRA) }
````

#### Task 24.4: `parse_set` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1003):

````text
set[expr_ty]: '{' a=star_named_expressions '}' { _PyAST_Set(a, EXTRA) }
````

#### Task 24.5: `parse_slices` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 866):

````text
slices[expr_ty]:
    | a=slice !',' { a }
    | a[asdl_expr_seq*]=','.(slice | starred_expression)+ [','] { _PyAST_Tuple(a, Load, EXTRA) }
````

#### Task 24.6: `parse_slice` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 870):

````text
slice[expr_ty]:
    | a=[expression] ':' b=[expression] c=[':' d=[expression] { d }] { _PyAST_Slice(a, b, c, EXTRA) }
    | a=named_expression { a }
````

#### Task 24.7: commit

Run `cargo fmt --all`. Commit with message `Parse the display rules`.

### Batch 25: prove group `display` (model: opus)

#### Task 25.1: actions

In `lean/Spec/Actions/Display.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 25.2: theorems

Prove `parse_<rule>_spec` for: `group`, `tuple`, `list`, `set`, `slices`, `slice`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 25.3: commit

Commit with message `Prove the display rules`.

### Batch 26: rules of group `dict` (model: sonnet)

Fixture group name: `dict`. Follow convention B for each task.

#### Task 26.1: `parse_dict` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1008):

````text
dict[expr_ty]:
    | '{' a=[double_starred_kvpairs] '}' {
        _PyAST_Dict(
            CHECK(asdl_expr_seq*, _PyPegen_get_keys(p, a)),
            CHECK(asdl_expr_seq*, _PyPegen_get_values(p, a)),
            EXTRA) }
    | '{' invalid_double_starred_kvpairs '}'
````

Notes: action helpers: `_PyPegen_get_keys`, `_PyPegen_get_values`; skip every `invalid_*` alternative.

#### Task 26.2: `parse_double_starred_kvpairs` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1016):

````text
double_starred_kvpairs[asdl_seq*]: a=','.double_starred_kvpair+ [','] { a }
````

#### Task 26.3: `parse_double_starred_kvpair` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1018):

````text
double_starred_kvpair[KeyValuePair*]:
    | '**' a=bitwise_or { _PyPegen_key_value_pair(p, NULL, a) }
    | kvpair
````

Notes: action helpers: `_PyPegen_key_value_pair`.

#### Task 26.4: `parse_kvpair` in `crates/seedbed_python/src/parser/display.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1022):

````text
kvpair[KeyValuePair*]: a=expression ':' b=expression { _PyPegen_key_value_pair(p, a, b) }
````

Notes: action helpers: `_PyPegen_key_value_pair`.

#### Task 26.5: commit

Run `cargo fmt --all`. Commit with message `Parse the dict rules`.

### Batch 27: prove group `dict` (model: opus)

#### Task 27.1: actions

In `lean/Spec/Actions/Dict.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 27.2: theorems

Prove `parse_<rule>_spec` for: `dict`, `double_starred_kvpairs`, `double_starred_kvpair`, `kvpair`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 27.3: commit

Commit with message `Prove the dict rules`.

### Batch 28: rules of group `comprehension` (model: sonnet)

Fixture group name: `comprehension`. Follow convention B for each task.

#### Task 28.1: `parse_for_if_clauses` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1027):

````text
for_if_clauses[asdl_comprehension_seq*]:
    | a[asdl_comprehension_seq*]=for_if_clause+ { a }
````

#### Task 28.2: `parse_for_if_clause` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1030):

````text
for_if_clause[comprehension_ty]:
    | 'async' 'for' a=star_targets 'in' ~ b=disjunction c[asdl_expr_seq*]=('if' z=disjunction { z })* {
        CHECK_VERSION(comprehension_ty, 6, "Async comprehensions are", _PyAST_comprehension(a, b, c, 1, p->arena)) }
    | 'for' a=star_targets 'in' ~ b=disjunction c[asdl_expr_seq*]=('if' z=disjunction { z })* {
        _PyAST_comprehension(a, b, c, 0, p->arena) }
    | invalid_for_if_clause
    | invalid_for_target
````

Notes: has a cut `~`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 28.3: `parse_listcomp` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1038):

````text
listcomp[expr_ty]:
    | '[' a=named_expression b=for_if_clauses ']' { _PyAST_ListComp(a, b, EXTRA) }
    | invalid_comprehension
````

Notes: skip every `invalid_*` alternative.

#### Task 28.4: `parse_setcomp` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1042):

````text
setcomp[expr_ty]:
    | '{' a=named_expression b=for_if_clauses '}' { _PyAST_SetComp(a, b, EXTRA) }
    | invalid_comprehension
````

Notes: skip every `invalid_*` alternative.

#### Task 28.5: `parse_genexp` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1046):

````text
genexp[expr_ty]:
    | '(' a=( assignment_expression | expression !':=') b=for_if_clauses ')' { _PyAST_GeneratorExp(a, b, EXTRA) }
    | invalid_comprehension
````

Notes: skip every `invalid_*` alternative.

#### Task 28.6: `parse_dictcomp` in `crates/seedbed_python/src/parser/comprehension.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1050):

````text
dictcomp[expr_ty]:
    | '{' a=kvpair b=for_if_clauses '}' { _PyAST_DictComp(a->key, a->value, b, EXTRA) }
    | invalid_dict_comprehension
````

Notes: skip every `invalid_*` alternative.

#### Task 28.7: commit

Run `cargo fmt --all`. Commit with message `Parse the comprehension rules`.

### Batch 29: prove group `comprehension` (model: opus)

#### Task 29.1: actions

In `lean/Spec/Actions/Comprehension.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 29.2: theorems

Prove `parse_<rule>_spec` for: `for_if_clauses`, `for_if_clause`, `listcomp`, `setcomp`, `genexp`, `dictcomp`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 29.3: commit

Commit with message `Prove the comprehension rules`.

### Batch 30: rules of group `argument` (model: sonnet)

Fixture group name: `argument`. Follow convention B for each task.

#### Task 30.1: `parse_arguments` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1057):

````text
arguments[expr_ty] (memo):
    | a=args [','] &')' { a }
    | invalid_arguments
````

Notes: memoised (`(memo)`); skip every `invalid_*` alternative.

#### Task 30.2: `parse_args` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1061):

````text
args[expr_ty]:
    | a[asdl_expr_seq*]=','.(starred_expression | ( assignment_expression | expression !':=') !'=')+ b=[',' k=kwargs {k}] {
        _PyPegen_collect_call_seqs(p, a, b, EXTRA) }
    | a=kwargs { _PyAST_Call(_PyPegen_dummy_name(p),
                          CHECK_NULL_ALLOWED(asdl_expr_seq*, _PyPegen_seq_extract_starred_exprs(p, a)),
                          CHECK_NULL_ALLOWED(asdl_keyword_seq*, _PyPegen_seq_delete_starred_exprs(p, a)),
                          EXTRA) }
````

Notes: action helpers: `_PyPegen_collect_call_seqs`, `_PyPegen_dummy_name`, `_PyPegen_seq_delete_starred_exprs`, `_PyPegen_seq_extract_starred_exprs`.

#### Task 30.3: `parse_kwargs` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1069):

````text
kwargs[asdl_seq*]:
    | a=','.kwarg_or_starred+ ',' b=','.kwarg_or_double_starred+ { _PyPegen_join_sequences(p, a, b) }
    | ','.kwarg_or_starred+
    | ','.kwarg_or_double_starred+
````

Notes: action helpers: `_PyPegen_join_sequences`.

#### Task 30.4: `parse_starred_expression` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1074):

````text
starred_expression[expr_ty]:
    | invalid_starred_expression_unpacking
    | '*' a=expression { _PyAST_Starred(a, Load, EXTRA) }
    | invalid_starred_expression
````

Notes: skip every `invalid_*` alternative.

#### Task 30.5: `parse_kwarg_or_starred` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1079):

````text
kwarg_or_starred[KeywordOrStarred*]:
    | invalid_kwarg
    | a=NAME '=' b=expression {
        _PyPegen_keyword_or_starred(p, CHECK(keyword_ty, _PyAST_keyword(a->v.Name.id, b, EXTRA)), 1) }
    | a=starred_expression { _PyPegen_keyword_or_starred(p, a, 0) }
````

Notes: action helpers: `_PyPegen_keyword_or_starred`; skip every `invalid_*` alternative.

#### Task 30.6: `parse_kwarg_or_double_starred` in `crates/seedbed_python/src/parser/argument.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1085):

````text
kwarg_or_double_starred[KeywordOrStarred*]:
    | invalid_kwarg
    | a=NAME '=' b=expression {
        _PyPegen_keyword_or_starred(p, CHECK(keyword_ty, _PyAST_keyword(a->v.Name.id, b, EXTRA)), 1) }
    | '**' a=expression { _PyPegen_keyword_or_starred(p, CHECK(keyword_ty, _PyAST_keyword(NULL, a, EXTRA)), 1) }
````

Notes: action helpers: `_PyPegen_keyword_or_starred`; skip every `invalid_*` alternative.

#### Task 30.7: commit

Run `cargo fmt --all`. Commit with message `Parse the argument rules`.

### Batch 31: prove group `argument` (model: opus)

#### Task 31.1: actions

In `lean/Spec/Actions/Argument.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 31.2: theorems

Prove `parse_<rule>_spec` for: `arguments`, `args`, `kwargs`, `starred_expression`, `kwarg_or_starred`, `kwarg_or_double_starred`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 31.3: commit

Commit with message `Prove the argument rules`.

### Batch 32: rules of group `fstring` (model: sonnet)

Fixture group name: `fstring`. Follow convention B for each task.

#### Task 32.1: `parse_string` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 990):

````text
string[expr_ty]: s[Token*]=STRING { _PyPegen_constant_from_string(p, s) }
````

Notes: action helpers: `_PyPegen_constant_from_string`.

#### Task 32.2: `parse_strings` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 991):

````text
strings[expr_ty] (memo):
    | invalid_string_tstring_concat
    | a[asdl_expr_seq*]=(fstring|string)+ { _PyPegen_concatenate_strings(p, a, EXTRA) }
    | a[asdl_expr_seq*]=tstring+ { _PyPegen_concatenate_tstrings(p, a, EXTRA) }
````

Notes: memoised (`(memo)`); action helpers: `_PyPegen_concatenate_strings`, `_PyPegen_concatenate_tstrings`; skip every `invalid_*` alternative.

#### Task 32.3: `parse_fstring` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 963):

````text
fstring[expr_ty]:
    | a=FSTRING_START b=fstring_middle* c=FSTRING_END { _PyPegen_joined_str(p, a, (asdl_expr_seq*)b, c) }
````

Notes: action helpers: `_PyPegen_joined_str`.

#### Task 32.4: `parse_fstring_middle` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 949):

````text
fstring_middle[expr_ty]:
    | fstring_replacement_field
    | t=FSTRING_MIDDLE { _PyPegen_constant_from_token(p, t) }
````

Notes: action helpers: `_PyPegen_constant_from_token`.

#### Task 32.5: `parse_fstring_replacement_field` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 952):

````text
fstring_replacement_field[expr_ty]:
    | '{' a=annotated_rhs debug_expr='='? conversion=[fstring_conversion] format=[fstring_full_format_spec] rbrace='}' {
        _PyPegen_formatted_value(p, a, debug_expr, conversion, format, rbrace, EXTRA) }
    | invalid_fstring_replacement_field
````

Notes: action helpers: `_PyPegen_formatted_value`; skip every `invalid_*` alternative.

#### Task 32.6: `parse_fstring_conversion` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 956):

````text
fstring_conversion[ResultTokenWithMetadata*]:
    | conv_token="!" conv=NAME { _PyPegen_check_fstring_conversion(p, conv_token, conv) }
````

Notes: action helpers: `_PyPegen_check_fstring_conversion`.

#### Task 32.7: `parse_fstring_full_format_spec` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 958):

````text
fstring_full_format_spec[ResultTokenWithMetadata*]:
    | colon=':' spec=fstring_format_spec* { _PyPegen_setup_full_format_spec(p, colon, (asdl_expr_seq *) spec, EXTRA) }
````

Notes: action helpers: `_PyPegen_setup_full_format_spec`.

#### Task 32.8: `parse_fstring_format_spec` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 960):

````text
fstring_format_spec[expr_ty]:
    | t=FSTRING_MIDDLE { _PyPegen_decoded_constant_from_token(p, t) }
    | fstring_replacement_field
````

Notes: action helpers: `_PyPegen_decoded_constant_from_token`.

#### Task 32.9: commit

Run `cargo fmt --all`. Commit with message `Parse the fstring rules`.

### Batch 33: prove group `fstring` (model: opus)

#### Task 33.1: actions

In `lean/Spec/Actions/Fstring.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 33.2: theorems

Prove `parse_<rule>_spec` for: `string`, `strings`, `fstring`, `fstring_middle`, `fstring_replacement_field`, `fstring_conversion`, `fstring_full_format_spec`, `fstring_format_spec`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 33.3: commit

Commit with message `Prove the fstring rules`.

### Batch 34: rules of group `tstring` (model: sonnet)

Fixture group name: `tstring`. Follow convention B for each task.

#### Task 34.1: `parse_tstring` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 982):

````text
tstring[expr_ty] (memo):
    | a=TSTRING_START b=tstring_middle* c=TSTRING_END {
        CHECK_VERSION(
            expr_ty,
            14,
            "t-strings are",
            _PyPegen_template_str(p, a, (asdl_expr_seq*)b, c)) }
````

Notes: memoised (`(memo)`); action helpers: `_PyPegen_template_str`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 34.2: `parse_tstring_middle` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 979):

````text
tstring_middle[expr_ty]:
    | tstring_replacement_field
    | t=TSTRING_MIDDLE { _PyPegen_constant_from_token(p, t) }
````

Notes: action helpers: `_PyPegen_constant_from_token`.

#### Task 34.3: `parse_tstring_replacement_field` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 975):

````text
tstring_replacement_field[expr_ty]:
    | '{' a=annotated_rhs debug_expr='='? conversion=[fstring_conversion] format=[tstring_full_format_spec] rbrace='}' {
        _PyPegen_interpolation(p, a, debug_expr, conversion, format, rbrace, EXTRA) }
    | invalid_tstring_replacement_field
````

Notes: action helpers: `_PyPegen_interpolation`; skip every `invalid_*` alternative.

#### Task 34.4: `parse_tstring_full_format_spec` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 973):

````text
tstring_full_format_spec[ResultTokenWithMetadata*]:
    | colon=':' spec=tstring_format_spec* { _PyPegen_setup_full_format_spec(p, colon, (asdl_expr_seq *) spec, EXTRA) }
````

Notes: action helpers: `_PyPegen_setup_full_format_spec`.

#### Task 34.5: `parse_tstring_format_spec` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 970):

````text
tstring_format_spec[expr_ty]:
    | t=TSTRING_MIDDLE { _PyPegen_decoded_constant_from_token(p, t) }
    | tstring_format_spec_replacement_field
````

Notes: action helpers: `_PyPegen_decoded_constant_from_token`.

#### Task 34.6: `parse_tstring_format_spec_replacement_field` in `crates/seedbed_python/src/parser/string.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 966):

````text
tstring_format_spec_replacement_field[expr_ty]:
    | '{' a=annotated_rhs debug_expr='='? conversion=[fstring_conversion] format=[tstring_full_format_spec] rbrace='}' {
        _PyPegen_formatted_value(p, a, debug_expr, conversion, format, rbrace, EXTRA) }
    | invalid_tstring_replacement_field
````

Notes: action helpers: `_PyPegen_formatted_value`; skip every `invalid_*` alternative.

#### Task 34.7: commit

Run `cargo fmt --all`. Commit with message `Parse the tstring rules`.

### Batch 35: prove group `tstring` (model: opus)

#### Task 35.1: actions

In `lean/Spec/Actions/Tstring.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 35.2: theorems

Prove `parse_<rule>_spec` for: `tstring`, `tstring_middle`, `tstring_replacement_field`, `tstring_full_format_spec`, `tstring_format_spec`, `tstring_format_spec_replacement_field`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 35.3: commit

Commit with message `Prove the tstring rules`.

### Batch 36: rules of group `lambda` (model: sonnet)

Fixture group name: `lambda`. Follow convention B for each task.

#### Task 36.1: `parse_lambdef` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 893):

````text
lambdef[expr_ty]:
    | 'lambda' a=[lambda_params] ':' b=expression {
        _PyAST_Lambda((a) ? a : CHECK(arguments_ty, _PyPegen_empty_arguments(p)), b, EXTRA) }
````

Notes: action helpers: `_PyPegen_empty_arguments`.

#### Task 36.2: `parse_lambda_params` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 897):

````text
lambda_params[arguments_ty]:
    | invalid_lambda_parameters
    | lambda_parameters
````

Notes: skip every `invalid_*` alternative.

#### Task 36.3: `parse_lambda_parameters` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 905):

````text
lambda_parameters[arguments_ty]:
    | a=lambda_slash_no_default b[asdl_arg_seq*]=lambda_param_no_default* c=lambda_param_with_default* d=[lambda_star_etc] {
        CHECK_VERSION(arguments_ty, 8, "Positional-only parameters are", _PyPegen_make_arguments(p, a, NULL, b, c, d)) }
    | a=lambda_slash_with_default b=lambda_param_with_default* c=[lambda_star_etc] {
        CHECK_VERSION(arguments_ty, 8, "Positional-only parameters are", _PyPegen_make_arguments(p, NULL, a, NULL, b, c)) }
    | a[asdl_arg_seq*]=lambda_param_no_default+ b=lambda_param_with_default* c=[lambda_star_etc] {
        _PyPegen_make_arguments(p, NULL, NULL, a, b, c) }
    | a=lambda_param_with_default+ b=[lambda_star_etc] { _PyPegen_make_arguments(p, NULL, NULL, NULL, a, b)}
    | a=lambda_star_etc { _PyPegen_make_arguments(p, NULL, NULL, NULL, NULL, a) }
````

Notes: action helpers: `_PyPegen_make_arguments`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 36.4: `parse_lambda_slash_no_default` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 915):

````text
lambda_slash_no_default[asdl_arg_seq*]:
    | a[asdl_arg_seq*]=lambda_param_no_default+ '/' ',' { a }
    | a[asdl_arg_seq*]=lambda_param_no_default+ '/' &':' { a }
````

#### Task 36.5: `parse_lambda_slash_with_default` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 919):

````text
lambda_slash_with_default[SlashWithDefault*]:
    | a=lambda_param_no_default* b=lambda_param_with_default+ '/' ',' { _PyPegen_slash_with_default(p, (asdl_arg_seq *)a, b) }
    | a=lambda_param_no_default* b=lambda_param_with_default+ '/' &':' { _PyPegen_slash_with_default(p, (asdl_arg_seq *)a, b) }
````

Notes: action helpers: `_PyPegen_slash_with_default`.

#### Task 36.6: `parse_lambda_star_etc` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 923):

````text
lambda_star_etc[StarEtc*]:
    | invalid_lambda_star_etc
    | '*' a=lambda_param_no_default b=lambda_param_maybe_default* c=[lambda_kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' ',' b=lambda_param_maybe_default+ c=[lambda_kwds] {
        _PyPegen_star_etc(p, NULL, b, c) }
    | a=lambda_kwds { _PyPegen_star_etc(p, NULL, NULL, a) }
````

Notes: action helpers: `_PyPegen_star_etc`; skip every `invalid_*` alternative.

#### Task 36.7: `parse_lambda_kwds` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 931):

````text
lambda_kwds[arg_ty]:
    | invalid_lambda_kwds
    | '**' a=lambda_param_no_default { a }
````

Notes: skip every `invalid_*` alternative.

#### Task 36.8: `parse_lambda_param_no_default` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 935):

````text
lambda_param_no_default[arg_ty]:
    | a=lambda_param ',' { a }
    | a=lambda_param &':' { a }
````

#### Task 36.9: `parse_lambda_param_with_default` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 938):

````text
lambda_param_with_default[NameDefaultPair*]:
    | a=lambda_param c=default ',' { _PyPegen_name_default_pair(p, a, c, NULL) }
    | a=lambda_param c=default &':' { _PyPegen_name_default_pair(p, a, c, NULL) }
````

Notes: action helpers: `_PyPegen_name_default_pair`.

#### Task 36.10: `parse_lambda_param_maybe_default` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 941):

````text
lambda_param_maybe_default[NameDefaultPair*]:
    | a=lambda_param c=default? ',' { _PyPegen_name_default_pair(p, a, c, NULL) }
    | a=lambda_param c=default? &':' { _PyPegen_name_default_pair(p, a, c, NULL) }
````

Notes: action helpers: `_PyPegen_name_default_pair`.

#### Task 36.11: `parse_lambda_param` in `crates/seedbed_python/src/parser/lambda.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 944):

````text
lambda_param[arg_ty]: a=NAME { _PyAST_arg(a->v.Name.id, NULL, NULL, EXTRA) }
````

#### Task 36.12: commit

Run `cargo fmt --all`. Commit with message `Parse the lambda rules`.

### Batch 37: prove group `lambda` (model: opus)

#### Task 37.1: actions

In `lean/Spec/Actions/Lambda.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 37.2: theorems

Prove `parse_<rule>_spec` for: `lambdef`, `lambda_params`, `lambda_parameters`, `lambda_slash_no_default`, `lambda_slash_with_default`, `lambda_star_etc`, `lambda_kwds`, `lambda_param_no_default`, `lambda_param_with_default`, `lambda_param_maybe_default`, `lambda_param`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 37.3: commit

Commit with message `Prove the lambda rules`.

### Batch 38: rules of group `star_target` (model: sonnet)

Fixture group name: `star_target`. Follow convention B for each task.

#### Task 38.1: `parse_star_targets` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1098):

````text
star_targets[expr_ty]:
    | a=star_target !',' { a }
    | a=star_target b=(',' c=star_target { c })* [','] {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, a, b)), Store, EXTRA) }
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 38.2: `parse_star_targets_list_seq` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1103):

````text
star_targets_list_seq[asdl_expr_seq*]: a[asdl_expr_seq*]=','.star_target+ [','] { a }
````

#### Task 38.3: `parse_star_targets_tuple_seq` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1105):

````text
star_targets_tuple_seq[asdl_expr_seq*]:
    | a=star_target b=(',' c=star_target { c })+ [','] { (asdl_expr_seq*) _PyPegen_seq_insert_in_front(p, a, b) }
    | a=star_target ',' { (asdl_expr_seq*) _PyPegen_singleton_seq(p, a) }
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`, `_PyPegen_singleton_seq`.

#### Task 38.4: `parse_star_target` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1109):

````text
star_target[expr_ty] (memo):
    | '*' a=(!'*' star_target) {
        _PyAST_Starred(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), Store, EXTRA) }
    | target_with_star_atom
````

Notes: memoised (`(memo)`); action helpers: `_PyPegen_set_expr_context`.

#### Task 38.5: `parse_target_with_star_atom` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1114):

````text
target_with_star_atom[expr_ty] (memo):
    | a=t_primary '.' b=NAME !t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Store, EXTRA) }
    | a=t_primary '[' b=slices ']' !t_lookahead { _PyAST_Subscript(a, b, Store, EXTRA) }
    | star_atom
````

Notes: memoised (`(memo)`).

#### Task 38.6: `parse_star_atom` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1119):

````text
star_atom[expr_ty]:
    | a=NAME { _PyPegen_set_expr_context(p, a, Store) }
    | '(' a=target_with_star_atom ')' { _PyPegen_set_expr_context(p, a, Store) }
    | '(' a=[star_targets_tuple_seq] ')' { _PyAST_Tuple(a, Store, EXTRA) }
    | '[' a=[star_targets_list_seq] ']' { _PyAST_List(a, Store, EXTRA) }
````

Notes: action helpers: `_PyPegen_set_expr_context`.

#### Task 38.7: commit

Run `cargo fmt --all`. Commit with message `Parse the star_target rules`.

### Batch 39: prove group `star_target` (model: opus)

#### Task 39.1: actions

In `lean/Spec/Actions/StarTarget.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 39.2: theorems

Prove `parse_<rule>_spec` for: `star_targets`, `star_targets_list_seq`, `star_targets_tuple_seq`, `star_target`, `target_with_star_atom`, `star_atom`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 39.3: commit

Commit with message `Prove the star_target rules`.

### Batch 40: rules of group `target` (model: sonnet)

Fixture group name: `target`. Follow convention B for each task.

#### Task 40.1: `parse_single_target` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1125):

````text
single_target[expr_ty]:
    | single_subscript_attribute_target
    | a=NAME { _PyPegen_set_expr_context(p, a, Store) }
    | '(' a=single_target ')' { a }
````

Notes: action helpers: `_PyPegen_set_expr_context`.

#### Task 40.2: `parse_single_subscript_attribute_target` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1130):

````text
single_subscript_attribute_target[expr_ty]:
    | a=t_primary '.' b=NAME !t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Store, EXTRA) }
    | a=t_primary '[' b=slices ']' !t_lookahead { _PyAST_Subscript(a, b, Store, EXTRA) }
````

#### Task 40.3: `parse_t_primary` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1134):

````text
t_primary[expr_ty]:
    | a=t_primary '.' b=NAME &t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Load, EXTRA) }
    | a=t_primary '[' b=slices ']' &t_lookahead { _PyAST_Subscript(a, b, Load, EXTRA) }
    | a=t_primary b=genexp &t_lookahead {
        _PyAST_Call(a, CHECK(asdl_expr_seq*, (asdl_expr_seq*)_PyPegen_singleton_seq(p, b)), NULL, EXTRA) }
    | a=t_primary '(' b=[arguments] ')' &t_lookahead {
        _PyAST_Call(a,
                 (b) ? ((expr_ty) b)->v.Call.args : NULL,
                 (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                 EXTRA) }
    | a=atom &t_lookahead { a }
````

Notes: left-recursive; action helpers: `_PyPegen_singleton_seq`.

#### Task 40.4: `parse_t_lookahead` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1146):

````text
t_lookahead: '(' | '[' | '.'
````

#### Task 40.5: `parse_del_targets` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1151):

````text
del_targets[asdl_expr_seq*]: a[asdl_expr_seq*]=','.del_target+ [','] { a }
````

#### Task 40.6: `parse_del_target` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1153):

````text
del_target[expr_ty] (memo):
    | a=t_primary '.' b=NAME !t_lookahead { _PyAST_Attribute(a, b->v.Name.id, Del, EXTRA) }
    | a=t_primary '[' b=slices ']' !t_lookahead { _PyAST_Subscript(a, b, Del, EXTRA) }
    | del_t_atom
````

Notes: memoised (`(memo)`).

#### Task 40.7: `parse_del_t_atom` in `crates/seedbed_python/src/parser/target.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1158):

````text
del_t_atom[expr_ty]:
    | a=NAME { _PyPegen_set_expr_context(p, a, Del) }
    | '(' a=del_target ')' { _PyPegen_set_expr_context(p, a, Del) }
    | '(' a=[del_targets] ')' { _PyAST_Tuple(a, Del, EXTRA) }
    | '[' a=[del_targets] ']' { _PyAST_List(a, Del, EXTRA) }
````

Notes: action helpers: `_PyPegen_set_expr_context`.

#### Task 40.8: commit

Run `cargo fmt --all`. Commit with message `Parse the target rules`.

### Batch 41: prove group `target` (model: opus)

#### Task 41.1: actions

In `lean/Spec/Actions/Target.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 41.2: theorems

Prove `parse_<rule>_spec` for: `single_target`, `single_subscript_attribute_target`, `t_primary`, `t_lookahead`, `del_targets`, `del_target`, `del_t_atom`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 41.3: commit

Commit with message `Prove the target rules`.

### Batch 42: rules of group `assignment` (model: sonnet)

Fixture group name: `assignment`. Follow convention B for each task.

#### Task 42.1: `parse_assignment` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 151):

````text
assignment[stmt_ty]:
    | a=NAME ':' b=expression c=['=' d=annotated_rhs { d }] {
        CHECK_VERSION(
            stmt_ty,
            6,
            "Variable annotation syntax is",
            _PyAST_AnnAssign(CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store)), b, c, 1, EXTRA)
        ) }
    | a=('(' b=single_target ')' { b }
         | single_subscript_attribute_target) ':' b=expression c=['=' d=annotated_rhs { d }] {
        CHECK_VERSION(stmt_ty, 6, "Variable annotations syntax is", _PyAST_AnnAssign(a, b, c, 0, EXTRA)) }
    | a[asdl_expr_seq*]=(z=star_targets '=' { z })+ b=annotated_rhs !'=' tc=[TYPE_COMMENT] {
         _PyAST_Assign(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | a=single_target b=augassign ~ c=annotated_rhs {
         _PyAST_AugAssign(a, b->kind, c, EXTRA) }
    | invalid_assignment
````

Notes: has a cut `~`; action helpers: `_PyPegen_set_expr_context`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 42.2: `parse_annotated_rhs` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 168):

````text
annotated_rhs[expr_ty]: yield_expr | star_expressions
````

#### Task 42.3: `parse_augassign` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 170):

````text
augassign[AugOperator*]:
    | '+=' { _PyPegen_augoperator(p, Add) }
    | '-=' { _PyPegen_augoperator(p, Sub) }
    | '*=' { _PyPegen_augoperator(p, Mult) }
    | '@=' { CHECK_VERSION(AugOperator*, 5, "The '@' operator is", _PyPegen_augoperator(p, MatMult)) }
    | '/=' { _PyPegen_augoperator(p, Div) }
    | '%=' { _PyPegen_augoperator(p, Mod) }
    | '&=' { _PyPegen_augoperator(p, BitAnd) }
    | '|=' { _PyPegen_augoperator(p, BitOr) }
    | '^=' { _PyPegen_augoperator(p, BitXor) }
    | '<<=' { _PyPegen_augoperator(p, LShift) }
    | '>>=' { _PyPegen_augoperator(p, RShift) }
    | '**=' { _PyPegen_augoperator(p, Pow) }
    | '//=' { _PyPegen_augoperator(p, FloorDiv) }
````

Notes: action helpers: `_PyPegen_augoperator`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 42.4: `parse_return_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 185):

````text
return_stmt[stmt_ty]:
    | 'return' a=[star_expressions] { _PyAST_Return(a, EXTRA) }
````

#### Task 42.5: `parse_raise_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 188):

````text
raise_stmt[stmt_ty]:
    | 'raise' a=expression b=['from' z=expression { z }] { _PyAST_Raise(a, b, EXTRA) }
    | 'raise' { _PyAST_Raise(NULL, NULL, EXTRA) }
````

#### Task 42.6: `parse_break_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 195):

````text
break_stmt[stmt_ty]:
    | 'break' { _PyAST_Break(EXTRA) }
````

#### Task 42.7: `parse_continue_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 198):

````text
continue_stmt[stmt_ty]:
    | 'continue' { _PyAST_Continue(EXTRA) }
````

#### Task 42.8: commit

Run `cargo fmt --all`. Commit with message `Parse the assignment rules`.

### Batch 43: prove group `assignment` (model: opus)

#### Task 43.1: actions

In `lean/Spec/Actions/Assignment.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 43.2: theorems

Prove `parse_<rule>_spec` for: `assignment`, `annotated_rhs`, `augassign`, `return_stmt`, `raise_stmt`, `break_stmt`, `continue_stmt`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 43.3: commit

Commit with message `Prove the assignment rules`.

### Batch 44: rules of group `simple` (model: sonnet)

Fixture group name: `simple`. Follow convention B for each task.

#### Task 44.1: `parse_global_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 201):

````text
global_stmt[stmt_ty]: 'global' a[asdl_expr_seq*]=','.NAME+ {
    _PyAST_Global(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) }
````

Notes: action helpers: `_PyPegen_map_names_to_ids`.

#### Task 44.2: `parse_nonlocal_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 204):

````text
nonlocal_stmt[stmt_ty]: 'nonlocal' a[asdl_expr_seq*]=','.NAME+ {
    _PyAST_Nonlocal(CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p, a)), EXTRA) }
````

Notes: action helpers: `_PyPegen_map_names_to_ids`.

#### Task 44.3: `parse_del_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 207):

````text
del_stmt[stmt_ty]:
    | 'del' a=del_targets &(';' | NEWLINE) { _PyAST_Delete(a, EXTRA) }
    | invalid_del_stmt
````

Notes: skip every `invalid_*` alternative.

#### Task 44.4: `parse_yield_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 211):

````text
yield_stmt[stmt_ty]: y=yield_expr { _PyAST_Expr(y, EXTRA) }
````

#### Task 44.5: `parse_assert_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 213):

````text
assert_stmt[stmt_ty]: 'assert' a=expression b=[',' z=expression { z }] { _PyAST_Assert(a, b, EXTRA) }
````

#### Task 44.6: `parse_import_stmt` in `crates/seedbed_python/src/parser/statement.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 215):

````text
import_stmt[stmt_ty]:
    | invalid_import
    | import_name
    | import_from
````

Notes: skip every `invalid_*` alternative.

#### Task 44.7: commit

Run `cargo fmt --all`. Commit with message `Parse the simple rules`.

### Batch 45: prove group `simple` (model: opus)

#### Task 45.1: actions

In `lean/Spec/Actions/Simple.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 45.2: theorems

Prove `parse_<rule>_spec` for: `global_stmt`, `nonlocal_stmt`, `del_stmt`, `yield_stmt`, `assert_stmt`, `import_stmt`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 45.3: commit

Commit with message `Prove the simple rules`.

### Batch 46: rules of group `import` (model: sonnet)

Fixture group name: `import`. Follow convention B for each task.

#### Task 46.1: `parse_import_name` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 223):

````text
import_name[stmt_ty]: 'import' a=dotted_as_names { _PyAST_Import(a, EXTRA) }
````

#### Task 46.2: `parse_import_from` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 225):

````text
import_from[stmt_ty]:
    | 'from' a=('.' | '...')* b=dotted_name 'import' c=import_from_targets {
        _PyPegen_checked_future_import(p, b->v.Name.id, c, _PyPegen_seq_count_dots(a), EXTRA) }
    | 'from' a=('.' | '...')+ 'import' b=import_from_targets {
        _PyAST_ImportFrom(NULL, b, _PyPegen_seq_count_dots(a), EXTRA) }
````

Notes: action helpers: `_PyPegen_checked_future_import`, `_PyPegen_seq_count_dots`.

#### Task 46.3: `parse_import_from_targets` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 230):

````text
import_from_targets[asdl_alias_seq*]:
    | '(' a=import_from_as_names [','] ')' { a }
    | import_from_as_names !','
    | '*' { (asdl_alias_seq*)_PyPegen_singleton_seq(p, CHECK(alias_ty, _PyPegen_alias_for_star(p, EXTRA))) }
    | invalid_import_from_targets
````

Notes: action helpers: `_PyPegen_alias_for_star`, `_PyPegen_singleton_seq`; skip every `invalid_*` alternative.

#### Task 46.4: `parse_import_from_as_names` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 235):

````text
import_from_as_names[asdl_alias_seq*]:
    | a[asdl_alias_seq*]=','.import_from_as_name+ { a }
````

#### Task 46.5: `parse_import_from_as_name` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 237):

````text
import_from_as_name[alias_ty]:
    | invalid_import_from_as_name
    | a=NAME b=['as' z=NAME { z }] { _PyAST_alias(
        a->v.Name.id, (b) ? ((expr_ty) b)->v.Name.id : NULL, EXTRA) }
````

Notes: skip every `invalid_*` alternative.

#### Task 46.6: `parse_dotted_as_names` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 242):

````text
dotted_as_names[asdl_alias_seq*]:
    | a[asdl_alias_seq*]=','.dotted_as_name+ { a }
````

#### Task 46.7: `parse_dotted_as_name` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 244):

````text
dotted_as_name[alias_ty]:
    | invalid_dotted_as_name
    | a=dotted_name b=['as' z=NAME { z }] { _PyAST_alias(
        a->v.Name.id, (b) ? ((expr_ty) b)->v.Name.id : NULL, EXTRA) }
````

Notes: skip every `invalid_*` alternative.

#### Task 46.8: `parse_dotted_name` in `crates/seedbed_python/src/parser/import.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 249):

````text
dotted_name[expr_ty]:
    | a=dotted_name '.' b=NAME { _PyPegen_join_names_with_dot(p, a, b) }
    | NAME
````

Notes: left-recursive; action helpers: `_PyPegen_join_names_with_dot`.

#### Task 46.9: commit

Run `cargo fmt --all`. Commit with message `Parse the import rules`.

### Batch 47: prove group `import` (model: opus)

#### Task 47.1: actions

In `lean/Spec/Actions/Import.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 47.2: theorems

Prove `parse_<rule>_spec` for: `import_name`, `import_from`, `import_from_targets`, `import_from_as_names`, `import_from_as_name`, `dotted_as_names`, `dotted_as_name`, `dotted_name`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 47.3: commit

Commit with message `Prove the import rules`.

### Batch 48: rules of group `branch` (model: sonnet)

Fixture group name: `branch`. Follow convention B for each task.

#### Task 48.1: `parse_compound_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 137):

````text
compound_stmt[stmt_ty]:
    | &('def' | '@' | 'async') function_def
    | &'if' if_stmt
    | &('class' | '@') class_def
    | &('with' | 'async') with_stmt
    | &('for' | 'async') for_stmt
    | &'try' try_stmt
    | &'while' while_stmt
    | match_stmt
````

#### Task 48.2: `parse_block` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 259):

````text
block[asdl_stmt_seq*] (memo):
    | NEWLINE INDENT a=statements DEDENT { a }
    | simple_stmts
    | invalid_block
````

Notes: memoised (`(memo)`); skip every `invalid_*` alternative.

#### Task 48.3: `parse_decorators` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 264):

````text
decorators[asdl_expr_seq*]: a[asdl_expr_seq*]=('@' f=named_expression NEWLINE { f })+ { a }
````

#### Task 48.4: `parse_if_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 379):

````text
if_stmt[stmt_ty]:
    | invalid_if_stmt
    | 'if' a=named_expression ':' b=block c=elif_stmt {
        _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, c)), EXTRA) }
    | 'if' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, EXTRA) }
````

Notes: action helpers: `_PyPegen_singleton_seq`; skip every `invalid_*` alternative.

#### Task 48.5: `parse_elif_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 384):

````text
elif_stmt[stmt_ty]:
    | invalid_elif_stmt
    | 'elif' a=named_expression ':' b=block c=elif_stmt {
        _PyAST_If(a, b, CHECK(asdl_stmt_seq*, _PyPegen_singleton_seq(p, c)), EXTRA) }
    | 'elif' a=named_expression ':' b=block c=[else_block] { _PyAST_If(a, b, c, EXTRA) }
````

Notes: action helpers: `_PyPegen_singleton_seq`; skip every `invalid_*` alternative.

#### Task 48.6: `parse_else_block` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 389):

````text
else_block[asdl_stmt_seq*]:
    | invalid_else_stmt
    | 'else' &&':' b=block { b }
````

Notes: has a forced token `&&`; skip every `invalid_*` alternative.

#### Task 48.7: `parse_while_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 396):

````text
while_stmt[stmt_ty]:
    | invalid_while_stmt
    | 'while' a=named_expression ':' b=block c=[else_block] { _PyAST_While(a, b, c, EXTRA) }
````

Notes: skip every `invalid_*` alternative.

#### Task 48.8: commit

Run `cargo fmt --all`. Commit with message `Parse the branch rules`.

### Batch 49: prove group `branch` (model: opus)

#### Task 49.1: actions

In `lean/Spec/Actions/Branch.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 49.2: theorems

Prove `parse_<rule>_spec` for: `compound_stmt`, `block`, `decorators`, `if_stmt`, `elif_stmt`, `else_block`, `while_stmt`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 49.3: commit

Commit with message `Prove the branch rules`.

### Batch 50: rules of group `loop_try` (model: sonnet)

Fixture group name: `loop_try`. Follow convention B for each task.

#### Task 50.1: `parse_for_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 403):

````text
for_stmt[stmt_ty]:
    | invalid_for_stmt
    | 'for' t=star_targets 'in' ~ ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] {
        _PyAST_For(t, ex, b, el, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'async' 'for' t=star_targets 'in' ~ ex=star_expressions ':' tc=[TYPE_COMMENT] b=block el=[else_block] {
        CHECK_VERSION(stmt_ty, 5, "Async for loops are", _PyAST_AsyncFor(t, ex, b, el, NEW_TYPE_COMMENT(p, tc), EXTRA)) }
    | invalid_for_target
````

Notes: has a cut `~`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 50.2: `parse_with_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 414):

````text
with_stmt[stmt_ty]:
    | invalid_with_stmt_indent
    | 'with' '(' a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' tc=[TYPE_COMMENT] b=block {
       _PyAST_With(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'with' a[asdl_withitem_seq*]=','.with_item+ ':' tc=[TYPE_COMMENT] b=block {
        _PyAST_With(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA) }
    | 'async' 'with' '(' a[asdl_withitem_seq*]=','.with_item+ ','? ')' ':' b=block {
       CHECK_VERSION(stmt_ty, 5, "Async with statements are", _PyAST_AsyncWith(a, b, NULL, EXTRA)) }
    | 'async' 'with' a[asdl_withitem_seq*]=','.with_item+ ':' tc=[TYPE_COMMENT] b=block {
       CHECK_VERSION(stmt_ty, 5, "Async with statements are", _PyAST_AsyncWith(a, b, NEW_TYPE_COMMENT(p, tc), EXTRA)) }
    | invalid_with_stmt
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 50.3: `parse_with_item` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 426):

````text
with_item[withitem_ty]:
    | e=expression 'as' t=star_target &(',' | ')' | ':') { _PyAST_withitem(e, t, p->arena) }
    | invalid_with_item
    | e=expression { _PyAST_withitem(e, NULL, p->arena) }
````

Notes: skip every `invalid_*` alternative.

#### Task 50.4: `parse_try_stmt` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 434):

````text
try_stmt[stmt_ty]:
    | invalid_try_stmt
    | 'try' &&':' b=block f=finally_block { _PyAST_Try(b, NULL, NULL, f, EXTRA) }
    | 'try' &&':' b=block ex[asdl_excepthandler_seq*]=except_block+ el=[else_block] f=[finally_block] { _PyAST_Try(b, ex, el, f, EXTRA) }
    | 'try' &&':' b=block ex[asdl_excepthandler_seq*]=except_star_block+ el=[else_block] f=[finally_block] {
        CHECK_VERSION(stmt_ty, 11, "Exception groups are",
                      _PyAST_TryStar(b, ex, el, f, EXTRA)) }
````

Notes: has a forced token `&&`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 50.5: `parse_except_block` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 446):

````text
except_block[excepthandler_ty]:
    | invalid_except_stmt_indent
    | 'except' e=expression ':' b=block {
        _PyAST_ExceptHandler(e, NULL, b, EXTRA) }
    | 'except' e=expression 'as' t=NAME ':' b=block {
        _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, EXTRA) }
    | 'except' e=expressions ':' b=block {
        CHECK_VERSION(
            excepthandler_ty,
            14,
            "except expressions without parentheses are",
            _PyAST_ExceptHandler(e, NULL, b, EXTRA)) }
    | 'except' ':' b=block { _PyAST_ExceptHandler(NULL, NULL, b, EXTRA) }
    | invalid_except_stmt
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 50.6: `parse_except_star_block` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 460):

````text
except_star_block[excepthandler_ty]:
    | invalid_except_star_stmt_indent
    | 'except' '*' e=expression ':' b=block {
        _PyAST_ExceptHandler(e, NULL, b, EXTRA) }
    | 'except' '*' e=expression 'as' t=NAME ':' b=block {
        _PyAST_ExceptHandler(e, ((expr_ty) t)->v.Name.id, b, EXTRA) }
    | 'except' '*' e=expressions ':' b=block {
        CHECK_VERSION(
            excepthandler_ty,
            14,
            "except expressions without parentheses are",
            _PyAST_ExceptHandler(e,  NULL, b, EXTRA)) }
    | invalid_except_star_stmt
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 50.7: `parse_finally_block` in `crates/seedbed_python/src/parser/compound.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 473):

````text
finally_block[asdl_stmt_seq*]:
    | invalid_finally_stmt
    | 'finally' &&':' a=block { a }
````

Notes: has a forced token `&&`; skip every `invalid_*` alternative.

#### Task 50.8: commit

Run `cargo fmt --all`. Commit with message `Parse the loop_try rules`.

### Batch 51: prove group `loop_try` (model: opus)

#### Task 51.1: actions

In `lean/Spec/Actions/LoopTry.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 51.2: theorems

Prove `parse_<rule>_spec` for: `for_stmt`, `with_stmt`, `with_item`, `try_stmt`, `except_block`, `except_star_block`, `finally_block`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 51.3: commit

Commit with message `Prove the loop_try rules`.

### Batch 52: rules of group `parameters` (model: sonnet)

Fixture group name: `parameters`. Follow convention B for each task.

#### Task 52.1: `parse_params` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 307):

````text
params[arguments_ty]:
    | invalid_parameters
    | parameters
````

Notes: skip every `invalid_*` alternative.

#### Task 52.2: `parse_parameters` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 311):

````text
parameters[arguments_ty]:
    | a=slash_no_default b[asdl_arg_seq*]=param_no_default* c=param_with_default* d=[star_etc] {
        CHECK_VERSION(arguments_ty, 8, "Positional-only parameters are", _PyPegen_make_arguments(p, a, NULL, b, c, d)) }
    | a=slash_with_default b=param_with_default* c=[star_etc] {
        CHECK_VERSION(arguments_ty, 8, "Positional-only parameters are", _PyPegen_make_arguments(p, NULL, a, NULL, b, c)) }
    | a[asdl_arg_seq*]=param_no_default+ b=param_with_default* c=[star_etc] {
        _PyPegen_make_arguments(p, NULL, NULL, a, b, c) }
    | a=param_with_default+ b=[star_etc] { _PyPegen_make_arguments(p, NULL, NULL, NULL, a, b)}
    | a=star_etc { _PyPegen_make_arguments(p, NULL, NULL, NULL, NULL, a) }
````

Notes: action helpers: `_PyPegen_make_arguments`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 52.3: `parse_slash_no_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 324):

````text
slash_no_default[asdl_arg_seq*]:
    | a[asdl_arg_seq*]=param_no_default+ '/' ',' { a }
    | a[asdl_arg_seq*]=param_no_default+ '/' &')' { a }
````

#### Task 52.4: `parse_slash_with_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 327):

````text
slash_with_default[SlashWithDefault*]:
    | a=param_no_default* b=param_with_default+ '/' ',' { _PyPegen_slash_with_default(p, (asdl_arg_seq *)a, b) }
    | a=param_no_default* b=param_with_default+ '/' &')' { _PyPegen_slash_with_default(p, (asdl_arg_seq *)a, b) }
````

Notes: action helpers: `_PyPegen_slash_with_default`.

#### Task 52.5: `parse_star_etc` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 331):

````text
star_etc[StarEtc*]:
    | invalid_star_etc
    | '*' a=param_no_default b=param_maybe_default* c=[kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' a=param_no_default_star_annotation b=param_maybe_default* c=[kwds] {
        _PyPegen_star_etc(p, a, b, c) }
    | '*' ',' b=param_maybe_default+ c=[kwds] {
        _PyPegen_star_etc(p, NULL, b, c) }
    | a=kwds { _PyPegen_star_etc(p, NULL, NULL, a) }
````

Notes: action helpers: `_PyPegen_star_etc`; skip every `invalid_*` alternative.

#### Task 52.6: `parse_kwds` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 341):

````text
kwds[arg_ty]:
    | invalid_kwds
    | '**' a=param_no_default { a }
````

Notes: skip every `invalid_*` alternative.

#### Task 52.7: commit

Run `cargo fmt --all`. Commit with message `Parse the parameters rules`.

### Batch 53: prove group `parameters` (model: opus)

#### Task 53.1: actions

In `lean/Spec/Actions/Parameters.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 53.2: theorems

Prove `parse_<rule>_spec` for: `params`, `parameters`, `slash_no_default`, `slash_with_default`, `star_etc`, `kwds`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 53.3: commit

Commit with message `Prove the parameters rules`.

### Batch 54: rules of group `parameter` (model: sonnet)

Fixture group name: `parameter`. Follow convention B for each task.

#### Task 54.1: `parse_param_no_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 358):

````text
param_no_default[arg_ty]:
    | a=param ',' tc=TYPE_COMMENT? { _PyPegen_add_type_comment_to_arg(p, a, tc) }
    | a=param tc=TYPE_COMMENT? &')' { _PyPegen_add_type_comment_to_arg(p, a, tc) }
````

Notes: action helpers: `_PyPegen_add_type_comment_to_arg`; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 54.2: `parse_param_no_default_star_annotation` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 361):

````text
param_no_default_star_annotation[arg_ty]:
    | a=param_star_annotation ',' tc=TYPE_COMMENT? { _PyPegen_add_type_comment_to_arg(p, a, tc) }
    | a=param_star_annotation tc=TYPE_COMMENT? &')' { _PyPegen_add_type_comment_to_arg(p, a, tc) }
````

Notes: action helpers: `_PyPegen_add_type_comment_to_arg`; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 54.3: `parse_param_with_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 364):

````text
param_with_default[NameDefaultPair*]:
    | a=param c=default ',' tc=TYPE_COMMENT? { _PyPegen_name_default_pair(p, a, c, tc) }
    | a=param c=default tc=TYPE_COMMENT? &')' { _PyPegen_name_default_pair(p, a, c, tc) }
````

Notes: action helpers: `_PyPegen_name_default_pair`; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 54.4: `parse_param_maybe_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 367):

````text
param_maybe_default[NameDefaultPair*]:
    | a=param c=default? ',' tc=TYPE_COMMENT? { _PyPegen_name_default_pair(p, a, c, tc) }
    | a=param c=default? tc=TYPE_COMMENT? &')' { _PyPegen_name_default_pair(p, a, c, tc) }
````

Notes: action helpers: `_PyPegen_name_default_pair`; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 54.5: `parse_param` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 370):

````text
param[arg_ty]: a=NAME b=annotation? { _PyAST_arg(a->v.Name.id, b, NULL, EXTRA) }
````

#### Task 54.6: `parse_param_star_annotation` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 371):

````text
param_star_annotation[arg_ty]: a=NAME b=star_annotation { _PyAST_arg(a->v.Name.id, b, NULL, EXTRA) }
````

#### Task 54.7: `parse_annotation` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 372):

````text
annotation[expr_ty]: ':' a=expression { a }
````

#### Task 54.8: `parse_star_annotation` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 373):

````text
star_annotation[expr_ty]: ':' a=star_expression { a }
````

#### Task 54.9: `parse_default` in `crates/seedbed_python/src/parser/parameter.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 374):

````text
default[expr_ty]: '=' a=expression { a } | invalid_default
````

Notes: skip every `invalid_*` alternative.

#### Task 54.10: commit

Run `cargo fmt --all`. Commit with message `Parse the parameter rules`.

### Batch 55: prove group `parameter` (model: opus)

#### Task 55.1: actions

In `lean/Spec/Actions/Parameter.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 55.2: theorems

Prove `parse_<rule>_spec` for: `param_no_default`, `param_no_default_star_annotation`, `param_with_default`, `param_maybe_default`, `param`, `param_star_annotation`, `annotation`, `star_annotation`, `default`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 55.3: commit

Commit with message `Prove the parameter rules`.

### Batch 56: rules of group `definition` (model: sonnet)

Fixture group name: `definition`. Follow convention B for each task.

#### Task 56.1: `parse_function_def` in `crates/seedbed_python/src/parser/definition.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 284):

````text
function_def[stmt_ty]:
    | d=decorators f=function_def_raw { _PyPegen_function_def_decorators(p, d, f) }
    | function_def_raw
````

Notes: action helpers: `_PyPegen_function_def_decorators`.

#### Task 56.2: `parse_function_def_raw` in `crates/seedbed_python/src/parser/definition.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 288):

````text
function_def_raw[stmt_ty]:
    | invalid_def_raw
    | 'def' n=NAME t=[type_params] '(' params=[params] ')' a=['->' z=expression { z }] ':' tc=[func_type_comment] b=block {
        _PyAST_FunctionDef(n->v.Name.id,
                        (params) ? params : CHECK(arguments_ty, _PyPegen_empty_arguments(p)),
                        b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, EXTRA) }
    | 'async' 'def' n=NAME t=[type_params] '(' params=[params] ')' a=['->' z=expression { z }] ':' tc=[func_type_comment] b=block {
        CHECK_VERSION(
            stmt_ty,
            5,
            "Async functions are",
            _PyAST_AsyncFunctionDef(n->v.Name.id,
                            (params) ? params : CHECK(arguments_ty, _PyPegen_empty_arguments(p)),
                            b, NULL, a, NEW_TYPE_COMMENT(p, tc), t, EXTRA)
        ) }
````

Notes: action helpers: `_PyPegen_empty_arguments`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 56.3: `parse_func_type_comment` in `crates/seedbed_python/src/parser/definition.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 1185):

````text
func_type_comment[Token*]:
    | NEWLINE t=TYPE_COMMENT &(NEWLINE INDENT) { t }  # Must be followed by indented block
    | invalid_double_type_comments
    | TYPE_COMMENT
````

Notes: skip every `invalid_*` alternative; `TYPE_COMMENT` never matches: the tokenizer does not produce it.

#### Task 56.4: `parse_class_def` in `crates/seedbed_python/src/parser/definition.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 269):

````text
class_def[stmt_ty]:
    | a=decorators b=class_def_raw { _PyPegen_class_def_decorators(p, a, b) }
    | class_def_raw
````

Notes: action helpers: `_PyPegen_class_def_decorators`.

#### Task 56.5: `parse_class_def_raw` in `crates/seedbed_python/src/parser/definition.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 273):

````text
class_def_raw[stmt_ty]:
    | invalid_class_def_raw
    | 'class' a=NAME t=[type_params] b=['(' z=[arguments] ')' { z }] ':' c=block {
        _PyAST_ClassDef(a->v.Name.id,
                     (b) ? ((expr_ty) b)->v.Call.args : NULL,
                     (b) ? ((expr_ty) b)->v.Call.keywords : NULL,
                     c, NULL, t, EXTRA) }
````

Notes: skip every `invalid_*` alternative.

#### Task 56.6: commit

Run `cargo fmt --all`. Commit with message `Parse the definition rules`.

### Batch 57: prove group `definition` (model: opus)

#### Task 57.1: actions

In `lean/Spec/Actions/Definition.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 57.2: theorems

Prove `parse_<rule>_spec` for: `function_def`, `function_def_raw`, `func_type_comment`, `class_def`, `class_def_raw`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 57.3: commit

Commit with message `Prove the definition rules`.

### Batch 58: rules of group `type_param` (model: sonnet)

Fixture group name: `type_param`. Follow convention B for each task.

#### Task 58.1: `parse_type_alias` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 670):

````text
type_alias[stmt_ty]:
    | "type" n=NAME t=[type_params] '=' b=expression {
        CHECK_VERSION(stmt_ty, 12, "Type statement is",
        _PyAST_TypeAlias(CHECK(expr_ty, _PyPegen_set_expr_context(p, n, Store)), t, b, EXTRA)) }
````

Notes: action helpers: `_PyPegen_set_expr_context`; `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 58.2: `parse_type_params` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 678):

````text
type_params[asdl_type_param_seq*]:
    | invalid_type_params
    | '[' t=type_param_seq ']' {
        CHECK_VERSION(asdl_type_param_seq *, 12, "Type parameter lists are", t) }
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 58.3: `parse_type_param_seq` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 683):

````text
type_param_seq[asdl_type_param_seq*]: a[asdl_type_param_seq*]=','.type_param+ [','] { a }
````

#### Task 58.4: `parse_type_param` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 685):

````text
type_param[type_param_ty] (memo):
    | a=NAME b=[type_param_bound] c=[type_param_default] { _PyAST_TypeVar(a->v.Name.id, b, c, EXTRA) }
    | invalid_type_param
    | '*' a=NAME b=[type_param_starred_default] { _PyAST_TypeVarTuple(a->v.Name.id, b, EXTRA) }
    | '**' a=NAME b=[type_param_default] { _PyAST_ParamSpec(a->v.Name.id, b, EXTRA) }
````

Notes: memoised (`(memo)`); skip every `invalid_*` alternative.

#### Task 58.5: `parse_type_param_bound` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 691):

````text
type_param_bound[expr_ty]: ':' e=expression { e }
````

#### Task 58.6: `parse_type_param_default` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 692):

````text
type_param_default[expr_ty]: '=' e=expression {
    CHECK_VERSION(expr_ty, 13, "Type parameter defaults are", e) }
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 58.7: `parse_type_param_starred_default` in `crates/seedbed_python/src/parser/type_param.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 694):

````text
type_param_starred_default[expr_ty]: '=' e=star_expression {
    CHECK_VERSION(expr_ty, 13, "Type parameter defaults are", e) }
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted.

#### Task 58.8: commit

Run `cargo fmt --all`. Commit with message `Parse the type_param rules`.

### Batch 59: prove group `type_param` (model: opus)

#### Task 59.1: actions

In `lean/Spec/Actions/TypeParam.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 59.2: theorems

Prove `parse_<rule>_spec` for: `type_alias`, `type_params`, `type_param_seq`, `type_param`, `type_param_bound`, `type_param_default`, `type_param_starred_default`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 59.3: commit

Commit with message `Prove the type_param rules`.

### Batch 60: rules of group `match` (model: sonnet)

Fixture group name: `match`. Follow convention B for each task.

#### Task 60.1: `parse_match_stmt` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 480):

````text
match_stmt[stmt_ty]:
    | "match" subject=subject_expr ':' NEWLINE INDENT cases[asdl_match_case_seq*]=case_block+ DEDENT {
        CHECK_VERSION(stmt_ty, 10, "Pattern matching is", _PyAST_Match(subject, cases, EXTRA)) }
    | invalid_match_stmt
````

Notes: `CHECK_VERSION` is dropped: every 3.14 feature is accepted; skip every `invalid_*` alternative.

#### Task 60.2: `parse_subject_expr` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 485):

````text
subject_expr[expr_ty]:
    | value=star_named_expression ',' values=star_named_expressions? {
        _PyAST_Tuple(CHECK(asdl_expr_seq*, _PyPegen_seq_insert_in_front(p, value, values)), Load, EXTRA) }
    | named_expression
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 60.3: `parse_case_block` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 490):

````text
case_block[match_case_ty]:
    | invalid_case_block
    | "case" pattern=patterns guard=guard? ':' body=block {
        _PyAST_match_case(pattern, guard, body, p->arena) }
````

Notes: skip every `invalid_*` alternative.

#### Task 60.4: `parse_guard` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 495):

````text
guard[expr_ty]: 'if' guard=named_expression { guard }
````

#### Task 60.5: `parse_patterns` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 497):

````text
patterns[pattern_ty]:
    | patterns[asdl_pattern_seq*]=open_sequence_pattern {
        _PyAST_MatchSequence(patterns, EXTRA) }
    | pattern
````

#### Task 60.6: `parse_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 502):

````text
pattern[pattern_ty]:
    | as_pattern
    | or_pattern
````

#### Task 60.7: `parse_as_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 506):

````text
as_pattern[pattern_ty]:
    | pattern=or_pattern 'as' target=pattern_capture_target {
        _PyAST_MatchAs(pattern, target->v.Name.id, EXTRA) }
    | invalid_as_pattern
````

Notes: skip every `invalid_*` alternative.

#### Task 60.8: `parse_or_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 511):

````text
or_pattern[pattern_ty]:
    | patterns[asdl_pattern_seq*]='|'.closed_pattern+ {
        asdl_seq_LEN(patterns) == 1 ? asdl_seq_GET(patterns, 0) : _PyAST_MatchOr(patterns, EXTRA) }
````

#### Task 60.9: `parse_closed_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 515):

````text
closed_pattern[pattern_ty] (memo):
    | literal_pattern
    | capture_pattern
    | wildcard_pattern
    | value_pattern
    | group_pattern
    | sequence_pattern
    | mapping_pattern
    | class_pattern
````

Notes: memoised (`(memo)`).

#### Task 60.10: commit

Run `cargo fmt --all`. Commit with message `Parse the match rules`.

### Batch 61: prove group `match` (model: opus)

#### Task 61.1: actions

In `lean/Spec/Actions/Match.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 61.2: theorems

Prove `parse_<rule>_spec` for: `match_stmt`, `subject_expr`, `case_block`, `guard`, `patterns`, `pattern`, `as_pattern`, `or_pattern`, `closed_pattern`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 61.3: commit

Commit with message `Prove the match rules`.

### Batch 62: rules of group `literal_pattern` (model: sonnet)

Fixture group name: `literal_pattern`. Follow convention B for each task.

#### Task 62.1: `parse_literal_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 526):

````text
literal_pattern[pattern_ty]:
    | value=signed_number !('+' | '-') { _PyAST_MatchValue(value, EXTRA) }
    | value=complex_number { _PyAST_MatchValue(value, EXTRA) }
    | value=strings { _PyAST_MatchValue(value, EXTRA) }
    | 'None' { _PyAST_MatchSingleton(Py_None, EXTRA) }
    | 'True' { _PyAST_MatchSingleton(Py_True, EXTRA) }
    | 'False' { _PyAST_MatchSingleton(Py_False, EXTRA) }
````

#### Task 62.2: `parse_literal_expr` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 535):

````text
literal_expr[expr_ty]:
    | signed_number !('+' | '-')
    | complex_number
    | &(STRING|FSTRING_START|TSTRING_START) strings
    | 'None' { _PyAST_Constant(Py_None, NULL, EXTRA) }
    | 'True' { _PyAST_Constant(Py_True, NULL, EXTRA) }
    | 'False' { _PyAST_Constant(Py_False, NULL, EXTRA) }
````

#### Task 62.3: `parse_complex_number` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 543):

````text
complex_number[expr_ty]:
    | real=signed_real_number '+' imag=imaginary_number {
        _PyAST_BinOp(real, Add, imag, EXTRA) }
    | real=signed_real_number '-' imag=imaginary_number  {
        _PyAST_BinOp(real, Sub, imag, EXTRA) }
````

#### Task 62.4: `parse_signed_number` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 549):

````text
signed_number[expr_ty]:
    | NUMBER
    | '-' number=NUMBER { _PyAST_UnaryOp(USub, number, EXTRA) }
````

#### Task 62.5: `parse_signed_real_number` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 553):

````text
signed_real_number[expr_ty]:
    | real_number
    | '-' real=real_number { _PyAST_UnaryOp(USub, real, EXTRA) }
````

#### Task 62.6: `parse_real_number` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 557):

````text
real_number[expr_ty]:
    | real=NUMBER { _PyPegen_ensure_real(p, real) }
````

Notes: action helpers: `_PyPegen_ensure_real`.

#### Task 62.7: `parse_imaginary_number` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 560):

````text
imaginary_number[expr_ty]:
    | imag=NUMBER { _PyPegen_ensure_imaginary(p, imag) }
````

Notes: action helpers: `_PyPegen_ensure_imaginary`.

#### Task 62.8: commit

Run `cargo fmt --all`. Commit with message `Parse the literal_pattern rules`.

### Batch 63: prove group `literal_pattern` (model: opus)

#### Task 63.1: actions

In `lean/Spec/Actions/LiteralPattern.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 63.2: theorems

Prove `parse_<rule>_spec` for: `literal_pattern`, `literal_expr`, `complex_number`, `signed_number`, `signed_real_number`, `real_number`, `imaginary_number`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 63.3: commit

Commit with message `Prove the literal_pattern rules`.

### Batch 64: rules of group `capture_pattern` (model: sonnet)

Fixture group name: `capture_pattern`. Follow convention B for each task.

#### Task 64.1: `parse_capture_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 563):

````text
capture_pattern[pattern_ty]:
    | target=pattern_capture_target { _PyAST_MatchAs(NULL, target->v.Name.id, EXTRA) }
````

#### Task 64.2: `parse_pattern_capture_target` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 566):

````text
pattern_capture_target[expr_ty]:
    | !"_" name=NAME !('.' | '(' | '=') {
        _PyPegen_set_expr_context(p, name, Store) }
````

Notes: action helpers: `_PyPegen_set_expr_context`.

#### Task 64.3: `parse_wildcard_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 570):

````text
wildcard_pattern[pattern_ty]:
    | "_" !'=' { _PyAST_MatchAs(NULL, NULL, EXTRA) }
````

#### Task 64.4: `parse_value_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 573):

````text
value_pattern[pattern_ty]:
    | attr=attr !('.' | '(' | '=') { _PyAST_MatchValue(attr, EXTRA) }
````

#### Task 64.5: `parse_attr` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 576):

````text
attr[expr_ty]:
    | value=name_or_attr '.' attr=NAME {
        _PyAST_Attribute(value, attr->v.Name.id, Load, EXTRA) }
````

Notes: left-recursive.

#### Task 64.6: `parse_name_or_attr` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 580):

````text
name_or_attr[expr_ty]:
    | attr
    | NAME
````

Notes: left-recursive.

#### Task 64.7: `parse_group_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 584):

````text
group_pattern[pattern_ty]:
    | '(' pattern=pattern ')' { pattern }
````

#### Task 64.8: commit

Run `cargo fmt --all`. Commit with message `Parse the capture_pattern rules`.

### Batch 65: prove group `capture_pattern` (model: opus)

#### Task 65.1: actions

In `lean/Spec/Actions/CapturePattern.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 65.2: theorems

Prove `parse_<rule>_spec` for: `capture_pattern`, `pattern_capture_target`, `wildcard_pattern`, `value_pattern`, `attr`, `name_or_attr`, `group_pattern`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 65.3: commit

Commit with message `Prove the capture_pattern rules`.

### Batch 66: rules of group `sequence_pattern` (model: sonnet)

Fixture group name: `sequence_pattern`. Follow convention B for each task.

#### Task 66.1: `parse_sequence_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 587):

````text
sequence_pattern[pattern_ty]:
    | '[' patterns=maybe_sequence_pattern? ']' { _PyAST_MatchSequence(patterns, EXTRA) }
    | '(' patterns=open_sequence_pattern? ')' { _PyAST_MatchSequence(patterns, EXTRA) }
````

#### Task 66.2: `parse_open_sequence_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 591):

````text
open_sequence_pattern[asdl_seq*]:
    | pattern=maybe_star_pattern ',' patterns=maybe_sequence_pattern? {
        _PyPegen_seq_insert_in_front(p, pattern, patterns) }
````

Notes: action helpers: `_PyPegen_seq_insert_in_front`.

#### Task 66.3: `parse_maybe_sequence_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 595):

````text
maybe_sequence_pattern[asdl_seq*]:
    | patterns=','.maybe_star_pattern+ ','? { patterns }
````

#### Task 66.4: `parse_maybe_star_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 598):

````text
maybe_star_pattern[pattern_ty]:
    | star_pattern
    | pattern
````

#### Task 66.5: `parse_star_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 602):

````text
star_pattern[pattern_ty] (memo):
    | '*' target=pattern_capture_target {
        _PyAST_MatchStar(target->v.Name.id, EXTRA) }
    | '*' wildcard_pattern {
        _PyAST_MatchStar(NULL, EXTRA) }
````

Notes: memoised (`(memo)`).

#### Task 66.6: commit

Run `cargo fmt --all`. Commit with message `Parse the sequence_pattern rules`.

### Batch 67: prove group `sequence_pattern` (model: opus)

#### Task 67.1: actions

In `lean/Spec/Actions/SequencePattern.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 67.2: theorems

Prove `parse_<rule>_spec` for: `sequence_pattern`, `open_sequence_pattern`, `maybe_sequence_pattern`, `maybe_star_pattern`, `star_pattern`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 67.3: commit

Commit with message `Prove the sequence_pattern rules`.

### Batch 68: rules of group `mapping_pattern` (model: sonnet)

Fixture group name: `mapping_pattern`. Follow convention B for each task.

#### Task 68.1: `parse_mapping_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 608):

````text
mapping_pattern[pattern_ty]:
    | '{' '}' {
        _PyAST_MatchMapping(NULL, NULL, NULL, EXTRA) }
    | '{' rest=double_star_pattern ','? '}' {
        _PyAST_MatchMapping(NULL, NULL, rest->v.Name.id, EXTRA) }
    | '{' items=items_pattern ',' rest=double_star_pattern ','? '}' {
        _PyAST_MatchMapping(
            CHECK(asdl_expr_seq*, _PyPegen_get_pattern_keys(p, items)),
            CHECK(asdl_pattern_seq*, _PyPegen_get_patterns(p, items)),
            rest->v.Name.id,
            EXTRA) }
    | '{' items=items_pattern ','? '}' {
        _PyAST_MatchMapping(
            CHECK(asdl_expr_seq*, _PyPegen_get_pattern_keys(p, items)),
            CHECK(asdl_pattern_seq*, _PyPegen_get_patterns(p, items)),
            NULL,
            EXTRA) }
````

Notes: action helpers: `_PyPegen_get_pattern_keys`, `_PyPegen_get_patterns`.

#### Task 68.2: `parse_items_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 626):

````text
items_pattern[asdl_seq*]:
    | ','.key_value_pattern+
````

#### Task 68.3: `parse_key_value_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 629):

````text
key_value_pattern[KeyPatternPair*]:
    | key=(literal_expr | attr) ':' pattern=pattern {
        _PyPegen_key_pattern_pair(p, key, pattern) }
````

Notes: action helpers: `_PyPegen_key_pattern_pair`.

#### Task 68.4: `parse_double_star_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 633):

````text
double_star_pattern[expr_ty]:
    | '**' target=pattern_capture_target { target }
````

#### Task 68.5: `parse_class_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 636):

````text
class_pattern[pattern_ty]:
    | cls=name_or_attr '(' ')' {
        _PyAST_MatchClass(cls, NULL, NULL, NULL, EXTRA) }
    | cls=name_or_attr '(' patterns=positional_patterns ','? ')' {
        _PyAST_MatchClass(cls, patterns, NULL, NULL, EXTRA) }
    | cls=name_or_attr '(' keywords=keyword_patterns ','? ')' {
        _PyAST_MatchClass(
            cls, NULL,
            CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p,
                CHECK(asdl_expr_seq*, _PyPegen_get_pattern_keys(p, keywords)))),
            CHECK(asdl_pattern_seq*, _PyPegen_get_patterns(p, keywords)),
            EXTRA) }
    | cls=name_or_attr '(' patterns=positional_patterns ',' keywords=keyword_patterns ','? ')' {
        _PyAST_MatchClass(
            cls,
            patterns,
            CHECK(asdl_identifier_seq*, _PyPegen_map_names_to_ids(p,
                CHECK(asdl_expr_seq*, _PyPegen_get_pattern_keys(p, keywords)))),
            CHECK(asdl_pattern_seq*, _PyPegen_get_patterns(p, keywords)),
            EXTRA) }
    | invalid_class_pattern
````

Notes: action helpers: `_PyPegen_get_pattern_keys`, `_PyPegen_get_patterns`, `_PyPegen_map_names_to_ids`; skip every `invalid_*` alternative.

#### Task 68.6: `parse_positional_patterns` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 658):

````text
positional_patterns[asdl_pattern_seq*]:
    | args[asdl_pattern_seq*]=','.pattern+ { args }
````

#### Task 68.7: `parse_keyword_patterns` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 661):

````text
keyword_patterns[asdl_seq*]:
    | ','.keyword_pattern+
````

#### Task 68.8: `parse_keyword_pattern` in `crates/seedbed_python/src/parser/pattern.rs`

Grammar (`crates/seedbed_python/grammar/python.gram` line 664):

````text
keyword_pattern[KeyPatternPair*]:
    | arg=NAME '=' value=pattern { _PyPegen_key_pattern_pair(p, arg, value) }
````

Notes: action helpers: `_PyPegen_key_pattern_pair`.

#### Task 68.9: commit

Run `cargo fmt --all`. Commit with message `Parse the mapping_pattern rules`.

### Batch 69: prove group `mapping_pattern` (model: opus)

#### Task 69.1: actions

In `lean/Spec/Actions/MappingPattern.lean`, write the tree each alternative of
these rules builds, transcribing the action in braces from `python.gram`.

#### Task 69.2: theorems

Prove `parse_<rule>_spec` for: `mapping_pattern`, `items_pattern`, `key_value_pattern`, `double_star_pattern`, `class_pattern`, `positional_patterns`, `keyword_patterns`, `keyword_pattern`. Remove each from
`pending_proofs.txt`.

Prove it: `make verify` and `make grammar`.

#### Task 69.3: commit

Commit with message `Prove the mapping_pattern rules`.

---

## Phase 7: closing

### Batch 70: the whole-file theorem and the corpus (model: opus)

#### Task 70.1: the theorem

Prove `parse_file_correct` for the complete grammar: for every source within the size bound,
`parse(tokenize(source))` returns, and its result is the tree the specification gives for rule
`file` on the tokens the lexical specification gives for the source, or an error exactly when the
specification has none. Add `parse_file_correct` to `theorems.txt`. Both pending lists must be
empty: `make grammar` passes with empty files.

#### Task 70.2: the standard library

Write `tools/corpus_ast.py` (as `corpus_tokens.py`, for trees) and a `corpus-ast` target. Every
`.py` file of Python 3.14's standard library that `ast.parse` accepts must give the same tree;
every file it refuses must be refused. Close every difference with a fixture, a fix and a
repaired proof. A difference here after the proofs are done means the specification's actions or
the grammar transcription are wrong: say which.

#### Task 70.3: commit

Commit with message `Prove the whole-file theorem and match CPython on the standard library`.

### Batch 71: measurements and write-up (model: sonnet)

#### Task 71.1: speed

Add a `bench` target that times `tokenize` and `parse` over the standard library with a release
build, and report bytes per second. For comparison only, time `python3.14 -c` running `ast.parse`
over the same files. Record both in `AGENTS.md`.

#### Task 71.2: write-up

Update `AGENTS.md`: `## Status` (what is proved, in plain words, and what is still only tested),
`## Proof cost` (final numbers), `## Architecture` (the parser as built). Remove statements that
are no longer true.

#### Task 71.3: commit

Commit with message `Record the final measurements`.

---

### Batch 72: syntax checks after parse (model: opus)

Decided by Vlad on 2026-12-15. CPython refuses some programs inside its tree-building actions, not
in the grammar: `'a' b'b'` (bytes mixed with text, `_PyPegen_concatenate_strings`), an invalid
f-string or t-string conversion (`f"{x!z}"`), and whatever else `AGENTS.md` lists under "Known
differences" as accepted here and refused by CPython when this batch starts. The specification's
actions cannot fail, and they stay that way. The refusals are a separate pass over the finished
tree, specified in Lean over the specification's tree and proved equal to the Rust pass. The parser
theorems do not change. Run this batch before Batch 71, so the write-up and the timings include it.

#### Task 72.1: the list of refusals

Collect every input class that seedbed accepts and `python3.14`'s `ast.parse` refuses: the entries
of `AGENTS.md`, plus a differential run of generated programs over every rule group. For each,
name the CPython action or check that refuses it. Leave out what the lexer already refuses and
what belongs to `invalid_*` rules (error messages, not acceptance). A refusal that needs the
decoded text of a string (an invalid escape sequence) is listed, and done only if the
specification can state it without decoding strings in full; otherwise it stays a documented
difference.

#### Task 72.2: the specification

`lean/Spec/Checks.lean`: `Spec.check : Node → Option CheckError`, a plain recursive function over
the specification's tree that returns the first refusal in source order, with one small function
per check. Examples by `decide +kernel` in `lean/Spec/Examples.lean`, each compared with
`ast.parse`.

#### Task 72.3: the Rust pass

`crates/seedbed_python/src/check.rs`: `check(source, tree) -> Result<(), ParseError>`, one loop
over `tree.nodes` (the arena is flat: no recursion, one loop per function), called by the public
entry point after `parse`. Test-first: reject fixtures under `resources/reject/checks/` that
`make ast` shows accepted before the pass exists. The error is `InvalidSyntax` at the start of the
offending node.

#### Task 72.4: the proof

`lean/Proofs/Check.lean`: the pass returns, and for a tree `t` with `Means (viewOf t) root v`,
`check source t` refuses exactly when `Spec.check v` does. Then restate the whole-file theorem for
the new entry point: tokenize, parse, then check agrees with the specification's tokens, `file`
and `Spec.check`. Add the theorem names to `theorems.txt`. If `Means` does not carry what a check
needs (a literal's kind, an identifier's text), extend `Means` for that field first and say so in
`AGENTS.md`; do not prove a check against less than it reads.

#### Task 72.5: cost

Time `parse` with and without the pass over the standard library in a release build and record
the difference in `AGENTS.md`.

Commit: `crates/seedbed_python/src/check.rs`, `crates/seedbed_python/src/lib.rs`,
`crates/seedbed_python/resources/reject/checks/**`, `lean/Spec/Checks.lean`,
`lean/Spec/Examples.lean`, `lean/Proofs/Check.lean`, `lean/SeedbedPython/**`,
`crates/seedbed_python/grammar/theorems.txt`, `AGENTS.md`.

## Out of scope

- Error messages. The 63 `invalid_*` rules exist to explain errors; seedbed reports the first
  error position only.
- Decoding literals: string escapes, numeric values, and NFKC normalisation of names. The tree
  holds source ranges. Rules that need values come later, as their own plan.
- Type comments, and the start rules `eval`, `interactive` and `func_type`.
- Python versions other than 3.14, and "needs Python 3.N" reporting.
- Encodings other than UTF-8.
- Compact `u32` offsets, and performance work in general: measured in Phase 7, tuned afterwards.
- CI on GitHub.

## Known risks

- Aeneas on a mutual group of 199 functions, and Lean's time to build it. Phase 1 measures 24.
- The size of the proofs. If Phase 1 shows the projection is out of reach, the gate offers a
  lighter proof for the bulk of the rules.
- CPython's left recursion and memoisation have no published formal meaning. The specification in
  `lean/Spec/Peg.lean` defines one; that it is what CPython does is tested, on fixtures and on the
  standard library, not proved.
- The actions in `lean/Spec/Actions/` are a second, hand-written description of the tree. They are
  checked against CPython only through the same tests as the Rust.
