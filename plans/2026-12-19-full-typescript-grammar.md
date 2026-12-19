# The entire TypeScript and TSX grammar, verified

2026-12-19 · seedbed · [Python grammar plan](2026-12-11-full-python-grammar.md)

## Goal

Given UTF-8 bytes and a file kind, return the committed tokens and a TypeScript syntax tree
through EOF, or a specific failure. Write the scanner, parser and syntax checks by hand in
`crates/seedbed_typescript`. Prove the translated Rust correct against an executable grammar
written by hand in Lean. Cover ordinary TypeScript, declaration files and TSX in the same core.

**Lean decides what a source file means.** A change to syntax starts with a production, its
tree action and a distinguishing example in Lean. The Rust implementation must then satisfy
the same contract. A compiler disagreement is evidence to investigate. A passing compiler
comparison cannot discharge a proof, and a Lean proof cannot establish Microsoft compatibility.

The first milestone is deliberately small. Parse a generic arrow and a generic JSX element in
the same file, distinguish a regex from division, then prove that failed alternatives leave
no tokens or nodes visible in the result. If we cannot prove those properties economically,
fix the design before expanding the grammar.

## Roadmap

There are 80 batches. Count rules and alternatives separately from the Lean inventory.
Start with the small grammar in phase 1. In phase 3, specify the remaining language using
the production lists in phases 4–9. Implement those rules in Rust only after their Lean
meaning, examples and dependencies are available.

| Phase | Batches | Evidence at the end |
|---|---|---|
| [0. Groundwork](#phase-0-groundwork) | 1–3 | Pinned oracle, coverage and translation checks |
| [1. First proof](#phase-1-prove-the-difficult-cases-on-a-small-grammar) | 4–6 | Two file modes |
| [2. Scanner](#phase-2-complete-the-lexical-specification-and-scanner) | 7–15 | All goals |
| [3. Lean grammar](#phase-3-fix-the-complete-grammar-in-lean) | 16–21 | No missing definitions |
| [4. Expressions](#phase-4-expressions-and-bindings) | 22–33 | Precedence and rollback |
| [5. Statements](#phase-5-statements-functions-and-classes) | 34–42 | Context and flow |
| [6. Types](#phase-6-the-typescript-type-grammar) | 43–52 | Nested type and value syntax |
| [7. Modules](#phase-7-declarations-and-modules) | 53–59 | Ambient files and module reparse |
| [8. TSX](#phase-8-tsx) | 60–65 | Names, JSX trees, ambiguity matrix |
| [9. Checks](#phase-9-syntax-checks-after-parsing) | 66–74 | Source-local refusals and regex |
| [10. Closure](#phase-10-close-the-grammar-and-measure-it) | 75–80 | Whole-file proof and parity |

## Language boundary

Use **TypeScript 6.0.3** as the proposed fixed comparison target. The package has a callable
parser, and we have exercised it on this checkout. Pin its exact npm integrity, source tag,
Node version and all options in the first batch. Keep Node and Microsoft's compiler in the
test tools only. An upgrade gets its own coverage audit, examples and reviewed Lean changes.

| Filename | Scanner and parser | Additional context |
|---|---|---|
| `.ts` | TS | Script or external module, according to the source |
| `.tsx` | TSX | JSX enabled, angle assertions disabled |
| `.mts`, `.cts` | TS | Retain the suffix for extension-specific restrictions |
| `.d.ts`, `.d.mts`, `.d.cts` | TS | Ambient entry, retain the module suffix |

Classify declaration suffixes first. Test TypeScript's arbitrary-extension declaration naming
(e.g. `style.d.css.ts`) in the file adapter. Pass the resulting facts as values to the verified
entry point. No filesystem reads, package resolution or implicit project settings in the core.

Cover all grammar alternatives reachable from these entries, including syntax inside type
annotations, JSX expressions and regex literals. Preserve comments, directives, literal
spellings and significant whitespace. Include the grammar checks that can be decided from
source, tree, file kind and the pinned language profile. Keep two observable entry points.

- `parse` handles scanning, parsing, tree construction and parser diagnostics. A recovered
  compiler tree with a parse error counts as refusal.
- `parse_checked` composes `parse` with the specified source-local checks. For example,
  `const x;` can produce a tree but fails the check for a missing initializer. Conversely
  `const x: string = 1` is syntactically valid at both entry points.

Exclude name resolution, assignability, type inference, declaration merging, JSX component
validation, emit, module loading, lint policy, recovery trees and diagnostic wording.
Plain JS/JSX file modes and the language embedded in JSDoc comments have separate entry
points outside this plan. Keep any JSDoc-like syntax reachable in ordinary TS type positions.

## Sources and conflict resolution

Start from [ECMA-262, 16th edition][es], especially clauses 5, 11–16, 22.2 and Annex B.
Use its lexical goals, parameterized productions, lookahead and early errors as the checklist
for the ECMAScript base. Record differences in the TS dialect. Cross-check extensions against
the [TypeScript handbook][jsx], [release notes][release], and the pinned [scanner][scanner],
[parser][parser], [syntax kinds][kinds] and [grammar checks][checker]. Read the corresponding
[compiler tests][cases] for examples. Neither a compiler call graph nor a list of node kinds
enumerates all alternatives.

1. Reduce a discrepancy to the smallest file, exact bytes, file kind, flags and failing phase.
2. Run the Lean example, Rust dump and compiler adapter separately. Check the adapter's spans,
   normalization and diagnostics before changing the language.
3. For an implementation bug, fix Rust and reprove it. For a grammar bug, change the Lean rule
   and example first, document the evidence, then repair Rust and the proof. If the theorem
   allowed the discrepancy, strengthen the representation relation as well.
4. Record any deliberate divergence with a named fixture, both expected outcomes, justification
   and a scope decision. Keep testing both outcomes. An unresolved difference blocks closure.

[es]: https://tc39.es/ecma262/2025/
[jsx]: https://www.typescriptlang.org/docs/handbook/jsx.html
[release]: https://www.typescriptlang.org/docs/handbook/release-notes/typescript-6-0.html
[scanner]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/scanner.ts
[parser]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/parser.ts
[kinds]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/types.ts
[checker]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/checker.ts
[cases]: https://github.com/microsoft/TypeScript/tree/v6.0.3/tests/cases
[program]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/program.ts#L2799-L2809

## Repository layout and build

Follow [AGENTS.md](../AGENTS.md) for the verified Rust subset, proof restrictions and commits.
Keep the Python paths intact. Python's [PEG](../lean/Spec/Peg.lean) reads a precomputed list of
Python token kinds. Give TS its own scanner interface and grammar. Extract a shared lemma only
after both implementations use the same statement.

```text
crates/seedbed_typescript/
  src/{lib,text,token,error,tree,scanner,parser,check}.rs
  src/{scanner,parser,check}/
  grammar/{sources.tsv,pending_spec.txt,pending_functions.txt,pending_proofs.txt,theorems.txt}
  resources/{scan,ast,reject,checks,limits}/
  examples/{ts_scan,ts_tree,ts_bench}.rs
lean/
  Spec/TypeScript/{Source,Token,Tree,Grammar,Eval,Checks,Examples,Inventory}.lean
  Spec/TypeScript/{Lexical,Rules,Actions}/
  SeedbedTypeScript/{Types,Funs}.lean
  Proofs/TypeScript/{View,RuleSpec,Assembly,File,CheckedFile,Coverage}.lean
  Proofs/TypeScript/{Lexical,Parser,Checks}/
tools/typescript/
  package.json  package-lock.json  oracle.mjs  compare.py  coverage.py  corpus.py
```

Use namespace `Spec.TypeScript` for the specification. It must build from Lean definitions
and pinned data alone. Check its transitive imports for any dependency on translated Rust,
proofs or Python syntax. Put conversions to Aeneas types in `Proofs.TypeScript.View`.
Only Charon and Aeneas write `lean/SeedbedTypeScript/`. Use Rust 1.96.0, edition 2024,
Lean 4.36.0 and the Aeneas release pinned by the Makefile. Keep the existing bans on
`sorry`, `admit`, `axiom`, `native_decide`, `omega`, `set_option` and comments in handwritten
Lean. Keep the verified crate free of unsafe code, dependencies, closures and nested loops.

## Contracts to prove

These are proposed interfaces. Freeze the exact Lean types and Rust signatures after the
first end-to-end proofs. The names below are targets for the implementation.

```text
scan(source, byte, goal)                → trivia × token × next | lexical error
rule(source, byte, context, rule, fuel) → hit(value, next, trace) | miss | error | exhausted
file(source, kind, fuel)                → tree × trace | error | exhausted
check(source, kind, tree, trace)        → first syntax violation | success
```

### The scanner

`goal` chooses normal punctuation, regex, template continuation, a type delimiter, JSX tag,
JSX attribute or JSX text. Include any extra bit that changes a result, such as tagged template
status. After the same preceding token `)`, `if (ok) /x/g.test(s)` needs a regex and `f(ok) / x / g`
needs division. The requesting production selects the goal. The [lexical grammar][goals] and
[compiler rescans][rescans] give the cases to test.

[goals]: https://tc39.es/ecma262/2025/#sec-ecmascript-language-lexical-grammar
[rescans]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/parser.ts#L2192-L2250

Prove `scan_correct` for each valid starting boundary and goal, including the error kind and
byte offset. Prove `scan_progress`, positive token width except EOF, ordered half-open byte
ranges and the exact preceding-line-break flag. EOF owns trailing trivia. Prove
`trace_rebuilds_source` for the successful file's committed trace, including comments and gaps.
Every byte occurs once. Speculative reads and inserted semicolons contribute no source bytes.

### The parser

Use finite rule IDs, named alternatives and typed tree actions in Lean. Describe ordered
choice, sequences, optional items, repetition, lookahead and commitment explicitly. A terminal
requests a lexical goal. Express precedence as grammar levels and associativity as folds.
Rust can use precedence climbing if proved equivalent. Avoid a second grammar in a generator.

Pass a byte position and immutable context. Track file mode, strictness, module status,
`in`, `yield`, `await`, return permission, decorator and ambient contexts, type restrictions
and the current precedence where relevant. Specify which flags reset across functions, class
bodies, type boundaries and JSX containers. A line break inside a block comment counts.
Keep logical state separate from capacities, arena lengths and cached scans.

For each rule `r` prove `parse_<r>_spec` about the actual translated `parse_<r>`. Quantify
over every well-formed state, context, position and budget, including failing invocations.

1. The computation returns a result in the Aeneas model, without panic or arithmetic failure.
2. A hit has exactly the specified end, trace and tree meaning. A miss restores the logical
   state. A committed syntax error agrees with the specified refusal and reporting policy.
3. Lookahead restores the cursor, context, trace and diagnostics even on success. A speculative
   lexical error is visible only on a committed branch. Exhaustion propagates through retries.
4. Existing arena nodes keep their meaning. New unreachable nodes cannot affect checks,
   traversal or returned tokens. Start without a cache. For any later cache, prove every read
   equivalent to evaluation. Key it by rule, offset, lexical goal, context and budget unless
   a theorem shows a component irrelevant. Invalidate entries with discarded trace references.

Use an append-only node arena with checked IDs. For tokens, try a vector with a logical end
and overwrite unused slots on retry. Only the live prefix is observable. This avoids requiring
`Vec::truncate` in translated code. Prove prefix preservation at each checkpoint. A committed
node must never point into discarded token storage. Store source ranges directly. Require
each node to reference only earlier IDs and immutable source data.

Define `Means source arena id value` by the reachable tree. Relate kind, every field, list
order, missing versus empty children, operators, raw ranges, decoded names where used, flags,
and punctuation facts consumed by checks. Prove child IDs valid and acyclic. A source-order
walk starts at the root, never by scanning all allocated nodes. Prove the traversal correspondence
before using it for early errors.

### Termination and whole files

Use remaining bytes for scanner loops and repeated items. Require progress on each iteration,
including lists with holes. Bound same-position calls by a decreasing grammar rank or a
finite precedence level. Reject nullable repetition and unguarded same-position cycles in
the Lean grammar. Deduct depth on recursive Rust cycles and bound finite lookahead retries.
Account separately for at most one top-level module reparse.

Prove the step lemmas for each call group, then assemble `AllSpec` by lexicographic induction
on budget, remaining bytes and rank. Prove `fuel_stable` for every non-exhausted answer and
`fuel_enough` from the grammar's progress and rank bounds. A candidate path bound is the
number of byte boundaries times the number of ranks, per pass. Charge sibling calls by
maximum depth. Prove the bound before using it. Separate logical fuel from
the measured stack budget and show how the implementation budget maps to the specification.

| Theorem | Required conclusion |
|---|---|
| `parse_total` | Every input returns a modeled result under stated platform bounds. |
| `parse_file_correct` | Within limits, tree through EOF or refusal agrees with Lean both ways. |
| `parse_file_limits` | Each refusal witnesses a failed size bound or exhausted evaluation. |
| `check_correct` | On a related file, the first violation or success agrees with Lean. |
| `parse_checked_correct` | The complete pipeline agrees with Lean from raw bytes onward. |

State the machine-word assumptions, maximum source, node and token counts, and checked
conversions explicitly. Give invalid UTF-8 its own result. No unconstrained error branch and
no premise assuming a successful parse. A failed checked allocation returns `TooLarge` even
during speculation. Bound all attempted allocations including lists, abandoned branches and
both module passes. The size of the reachable tree alone gives no such bound. Prove a
sufficient-budget corollary excluding resource errors from these bounds and the depth lemma.
Measure native stack and allocation separately. The proof concerns translated code
under the toolchain's model. It does not certify compiler binaries or physical memory availability.

## Working through the plan

Each production below is a unit of work. Group related rules for navigation. Split a batch
into independently checked local commits following the repository's size guidance. Keep a
behavior change with its tests and the translation needed by the hook. Do not edit the next
checkpoint until the previous one passes. Never push as part of this plan.

1. Write the Lean production, guard, action and examples. Exercise each alternative and the
   first conflicting prefix. Use kernel-checked examples for small witnesses.
2. Add full-file fixtures and a failing targeted comparison before implementing Rust. Include
   a rejection and a nearby valid form whenever a branch can refuse. For a branch reachable
   only through a helper, add a direct invocation as well.
3. Implement `parse_<rule>` in the named parser module, `scan_<rule>` for a lexical rule,
   or `check_<rule>` for a later restriction. Use explicit enums, checked indexing and one
   loop per function. Run targeted tests, `make translate-ts` and inspect the translation.
4. Prove the corresponding `_spec`, update assembly, generate the coverage report and run
   the fixture group again. Keep staged grammars closed over their dependencies. Prove stage
   theorems only for the named subset. A pending rule cannot silently succeed or certify the
   final grammar. Retain the subset examples as regression tests of the full grammar.
5. Review the staged diff and run `make check` through the normal pre-commit hook. Update
   `AGENTS.md` at each phase boundary with remaining coverage, limits and measurements.

## Phase 0. Groundwork

### Batch 1. Pin the oracle and inventory the language

1. Lock `typescript@6.0.3` under `tools/typescript/`. The initial probes used Node 26.13.1.
   Record the exact runtime pin. Install with `npm ci --ignore-scripts` there. Verify the
   loaded package version on every run. Make `make ts-tools` the explicit bootstrap command.
2. Build `sources.tsv` as an independent audit of the base productions, TS additions and
   overrides, TSX, lexical goals and later checks. Give each source alternative a stable ID,
   upstream anchor, mode, owner and Lean rule/alternative ID. Classify recovery, JSDoc-only,
   emit-only and semantic branches with reasons. Review all reachable parser decisions,
   all scanner rescans and all syntax node families against that list.
3. Seed `Inventory.lean` with the corresponding finite IDs. The source table tracks coverage
   only. It cannot define syntax. Emit a sorted manifest from Lean. Begin with the expected
   rule, alternative and mode. As each body lands, derive its outgoing references, action,
   check and fixture IDs. Compute reachability from every file mode, including references
   inside predicates. Reconcile both directions. Count the rules from this inventory.
   Python's 199 rules give no count for TS.

For example, the row for a generic arrow names `arrow_function.generic`, the TS and TSX
guards, its source anchor, its owner in batch 33 and positive fixtures in both modes. Lean
exports the actual references to `type_parameters`, `parameter_list` and `concise_body`.
If the arrow loses its reference to the body, the diff must expose the removed edge even
when another production still reaches `concise_body`. Store a reviewed manifest snapshot.

Use the following audit of the pinned `SyntaxKind` enum to catch missing families. Count
numeric values once, giving aliases the same identity. These numbers belong only to the
adapter. No number from this table defines a production or a tag in the verified core.

| Values in 6.0.3 | What the inventory must account for |
|---|---|
| 0–166 | Tokens, trivia, literals, names, punctuation, keywords and special values |
| 167–182 | Qualified and computed names, parameters, decorators, members and signatures |
| 183–206 | Type nodes from predicates through import types |
| 207–209 | Binding patterns and elements |
| 210–241 | Expressions, template spans, synthetic expressions and empty class elements |
| 242–270 | Blocks, statements, declarations, module bodies and case blocks |
| 271–284 | Import/export forms, missing declarations and external module references |
| 285–296 | JSX elements, fragments, attributes, containers and namespaced names |
| 297–308 | Clauses, heritage, attributes, properties, enum members and the source file |
| 309–358 | Bundles, JSDoc nodes, syntax lists and emit helpers. Audit reachable exceptions. |

Fail the adapter if the expected count of 359 values changes. For each value record its
projection, a tested mapping to a more general node, or the reason it is unreachable.
For example, `JSDocAllType` occurs in ordinary TS. An exclusion by enum interval would
lose real parse results. Cross-check alternatives that share a kind, such as the two
different associativities represented by `BinaryExpression`.

### Batch 2. Connect coverage, translation and verification

1. Add `make ts-grammar`. Track precisely the missing spec, Rust and proof obligations in
   the three pending lists. Mark partial alternatives individually. Reject duplicate, stale,
   unknown or silently removed IDs. Compare with the last committed inventory on changes.
   A newly discovered omission requires an explicit source audit and regression fixture.
   Never return a completed ID to pending to make a test pass.
2. Generate or write typed witnesses in `Coverage.lean` applying each finished theorem to
   its required type and translated function. Include the whole-file statements and guard
   against mismatched or vacuous theorem types. Scope the [Python check](../tools/check_grammar.py)
   to Python proofs so a TS theorem called `parse_file_correct` cannot satisfy it.
3. Add a verified `#![no_std]` crate with `alloc`, workspace lints and no dependencies or build
   script. Start with a real source-boundary operation and its Lean specification. Add a
   `SeedbedTypeScript` default library to [Lake](../lean/lakefile.lean). Existing submodule
   globs include the handwritten TS files. Keep the two translations in distinct LLBC files
   and distinct output directories. Give example binaries unique names across the workspace.
   Add `make translate-ts` using the existing Charon preset and Aeneas flags, with
   `lean/llbc/seedbed_typescript.llbc` as input to the Lean backend. Check the Rust package
   name and namespace in a generated type before writing the first proof import.
4. Extend [Make](../Makefile) so `translate`, `verify`, `generated`, `grammar` and `check`
   cover both languages. Detect changed, missing and untracked output, forbidden proof escapes,
   hand edits and warnings. Keep `make verify-ts` for iteration. Run Lake from `lean/` with
   `env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail`. Rehearse a missing
   witness, a stale generated file and a Python name collision in an isolated checkout.

For quick feedback use `cargo test --locked -p seedbed_typescript` and
`cargo clippy --locked -p seedbed_typescript --all-targets -- -D warnings` with rustup's
Cargo first on `PATH`. Run `make core` and `make ts-grammar` before the longer checks.
Regenerate after each Rust change. Include the exact generated diff with the behavior
whenever separating it would leave a broken verification commit.

### Batch 3. Make the three-way comparison reproducible

1. Build `tools/typescript/oracle.mjs` around `createSourceFile`. Pass the original filename,
   `ScriptTarget.ESNext`, explicit `ScriptKind.TS` or `TSX`, parent links on, JSDoc parsing off,
   and the default source-based external-module indicator. Run one process over a sorted list.
   Never execute the input, transpile it, or load a project's plugins.
2. Assert that the pinned internal `parseDiagnostics` field exists. Compare its error status
   with [syntactic diagnostics][program] on a control suite. For later checks use an isolated
   in-memory Program with the same files, target and script kinds, module ESNext, module
   detection Legacy, JSX Preserve, `noResolve`, `noEmit` and `noLib` on, `types: []`,
   `strict`, `alwaysStrict` and `skipLibCheck` off. Pass the same SourceFile to
   the program and assert the resulting context. Check grammar diagnostics individually
   on unsuppressed fixtures. A type error, unrelated diagnostic or zero exit status from a
   recovering parser never determines syntax success.
3. Build a single UTF-16 boundary to UTF-8 byte table per file. Preserve leading BOM, CRLF,
   U+2028, U+2029 and non-BMP characters. Reject a boundary inside a surrogate pair. Compare
   original spelling by slicing bytes. Use raw `pos` for JSX text, `getStart(file, false)`
   for ordinary syntax nodes, `end` for their exclusive ends and `0..length` for the file.
   Test comments before a node, trailing spaces and all-whitespace JSX children explicitly.
4. Define a field schema in Lean. Give each kind a stable name, ordered fields and presence
   rules. Map compiler enum constants explicitly since reverse numeric lookup has aliases.
   Compare all relevant syntax fields, including token flags, modifiers, type arguments,
   parentheses, holes and trailing commas. Ignore compiler caches, parents, symbols and
   synthetic metadata by an explicit list. Fail on any unclassified syntax kind or field.
   Preserve legal zero-width constructs. Give diagnostic-only placeholders a named projection.
5. Specify a canonical dump and exercise the adapter on known trees in this batch.
   Connect Lean evaluation and a Rust example in batch 5. Compare all
   three results with `compare.py`, printing the first field path, spans, source excerpt,
   mode, goal and reproduction command. Run small Lean examples in the kernel as well.
   Use compiler scanner calls with explicit rescan operations for individual lexical probes.
   For files compare the committed trace with Lean and cross-check token boundaries against
   parser-selected compiler leaves where available. A standalone `scan()` loop loses context.

#### Fixture contract

Use `resources/<suite>/<group>/<rule>__<n>.<suffix>`. Preserve multi-part suffixes. Record
the intended alternative, phase, expected mode and named check in the coverage manifest.
Require evidence that each accepting fixture reaches its alternative in the committed Lean
derivation. Check lookahead decisions separately. A file can cover more than one rule.

| Suite | Passing condition |
|---|---|
| `scan` | A byte position and goal give the expected token, trivia or lexical error. |
| `ast` | All three accept through EOF with equal projected trees and ranges. |
| `reject` | The compiler reports a parse error and both implementations refuse in that phase. |
| `checks` | Parse succeeds. A named check and a passing near-miss match the specification. |
| `limits` | The specified bound fails and the next smaller witness succeeds as predicted. |

Add `make ts-scan`, `make ts-ast`, `make ts-checks` and `make ts-limits`. Support
`ONLY=group`, `group/rule` and `group/rule__n`. Fail on an empty selection, missing suite,
unavailable oracle, crash, timeout or unknown result. An unsupported feature or a resource
error cannot pass a rejection fixture. Keep invalid byte sequences outside the JS adapter.
Run `reject` alongside `ast`. Hook each suite into `make check` as it lands. Require all
five at closure. Compare Lean and the compiler for pending implementation rows. Enable
the three-way comparison in the same commit that finishes the corresponding rule.

## Phase 1. Prove the difficult cases on a small grammar

### Batch 4. Specify a closed slice

Build `Spec.TypeScript` first. Define bytes, spans, goals, trivia, a finite grammar, values
and actions. Start with ASCII names, integers, punctuation, comments, explicit separators,
a simple regex body, `const`, `if`, expression statements and EOF. Allow only the forms
needed below. Each production in this slice has a permanent rule ID and temporary coverage
of just its listed alternatives. Keep the missing alternatives pending.

```text
file           ::= statement* EOF
statement      ::= "const" name annotation? "=" expression ";"
                 | "if" "(" expression ")" statement | expression ";"
annotation     ::= ":" type
type           ::= "number" | name type_arguments?
type_arguments ::= "<" type ("," type)* ">"
expression     ::= generic_arrow | binary
generic_arrow  ::= "<" name ","? ">" "(" name annotation? ")" "=>" expression
binary         ::= postfix (("/" | ">>") postfix)*
postfix        ::= primary ("." name | type_arguments? "(" expression? ")")*
primary        ::= name | integer | regex | "(" expression ")" | jsx_self_closing
jsx_self_closing ::= "<" name type_arguments? (name "=" "{" expression "}")* "/" ">"
```

This lists the shapes to implement. Define the guards and precedence in Lean. Division binds
more tightly than shift. In TSX the slice requires the comma in a single bare arrow type
parameter. Give `number` its own type node. Admit JSX only in TSX. Test each failed guard.
Keep angle assertions and constrained type parameters pending until their full rules arrive.

### Batch 5. Exercise the scanner and the tree together

Implement `scanner.rs`, `parser.rs` and a small arena. Run the first live comparison of
Lean, Rust and the pinned compiler. Add each example as a separate file, then combine
compatible rows in one TSX file. The examples below were probed with TS 6.0.3.

| Input | Observation |
|---|---|
| `if (ok) /x/g.test(s);` | One regex literal at statement start. |
| `f(ok) / x / g;` | Two left-associated divisions after a call. |
| `const box: Box<Box<number>> = value;` | Distinct closing angles in a type. |
| `const n = a >> b;` | One shift in an expression. |
| `const id = <T>(x: T) => x;` | TS accepts the arrow. TSX reports a parse error. |
| `const id = <T,>(x: T) => x;` | Both modes accept an arrow with a trailing comma. |
| `const view = <Box<T> x={id<T>(a)} />;` | TSX returns from type and expression to tag. |
| `const x = 1; )` | Refuse the stray closing token after a complete declaration. |

Test empty and trivia-only files, a missing `>`, a missing container brace and an unfinished
regex. Force a failed type-argument attempt that must leave the cursor available to a binary
operator. If the slice has no relational fallback yet, assert a direct speculative miss and
add the whole-file pair with the relational rules. Force depth exhaustion inside that attempt.

#### Worked example for the first proof

Use the exact 27 ASCII bytes of `const id = <T,>(x: T) => x;` without a final newline.
Add `ast/arrow/arrow_function__1.tsx` under `resources/`. The pinned compiler produced the
following positions. Check them independently in Lean before accepting the projection.

```text
SourceFile 0..27
  VariableStatement 0..27
    VariableDeclarationList 0..26 const
      VariableDeclaration 6..26
        Identifier 6..8 id
        ArrowFunction 11..26
          TypeParameter 12..13 T    typeParameters.hasTrailingComma = true
          Parameter 16..20
            Identifier 16..17 x
            TypeReference 19..20 T
          EqualsGreaterThanToken 22..24
          Identifier 25..26 x
  EndOfFileToken 27..27
```

This excerpt highlights the relevant fields. The real dump must also include the identifier
children of the type parameter and reference, absent optional fields and the token trace.
The arrow proof assumes related callee results, derives the comma guard from the source,
builds the parameter and body meanings, then extends `Means` at the arrow's new ID.
The caller proves the semicolon belongs to the statement. Assembly supplies the callee
proofs and discharges the assumptions. Remove the comma in a second file. Require a TSX
parse refusal and a TS arrow with a false trailing-comma flag and adjusted ranges.

### Batch 6. Close the slice and record the cost

1. Prove the scanner and trace lemmas, arena extension, rollback and the expression/type/JSX
   call cycle. Assemble the first closed file theorem. In a separate small step add a checked
   refusal, such as duplicate JSX attributes, and prove the composition. In a direct test,
   roll back a candidate with duplicate attributes and commit a clean root. The discarded
   attributes must be invisible to the check.
2. Exercise an intentionally wrong scanner goal, associativity and end range in an isolated
   copy. Identify the exact failed proof and fixture for each. Check the dependencies of
   headline theorems with `#print axioms` and compare with the Python baseline.
3. Record Rust and Lean sizes separately, mutual block size, elapsed translation, cold and
   warm verification, stack at the deepest successful input, and allocations on failed
   attempts. Document one complete template each for a guard, loop, recursion and check.
4. Expand only once both modes and failures satisfy the contracts. If a mutual block overwhelms
   Aeneas, split nonrecursive helpers, then try explicit frames for the recursive path. If
   retries are expensive, measure the repeated call keys before adding a cache. Keep the
   proof obligations unchanged.

## Phase 2. Complete the lexical specification and scanner

Each batch owns `Spec/TypeScript/Lexical/<Group>.lean`, `src/scanner/<group>.rs` and the
corresponding lexical proof module. Start with goal-specific probes, including a nonzero
offset. Repeat the test inside a file as soon as the consuming rule is available.

### Batch 7. Source characters and trivia

- `source_character`, `utf8_sequence` and `source_start` validate UTF-8, enforce checked byte
  offsets and handle an initial BOM and hashbang. Test truncated, overlong, surrogate and
  out-of-range sequences. Compare NUL in a string, comment and ordinary source independently.
- `white_space`, `line_terminator`, `line_terminator_sequence`, `single_line_comment`,
  `multi_line_comment` and `trivia` distinguish LF, CR, CRLF, LS and PS. Include Unicode
  spaces, U+FEFF, unterminated comments, conflict markers and hashbang placement.
- Prove the line-break flag iff the consumed trivia contains a terminator. Test the same
  bytes as JSX text. Record the scanner's treatment of HTML-like comment prefixes per mode.

### Batch 8. Names, escaped identifiers and keywords

- `unicode_escape`, `identifier_start`, `identifier_part`, `identifier_name` and
  `private_identifier` cover `$`, underscore, ID_Start/ID_Continue, ZWNJ/ZWJ, astral scalars,
  fixed and braced escapes, and `#`. Pin Unicode data and review any difference from the
  compiler tables. Verify sorted, disjoint ranges and compiled lookup against the Lean set.
- `keyword` and `contextual_word` retain raw spelling, decoded identity and escape flags.
  Distinguish property names, bindings, escaped reserved words and contextual keywords.
  Test `obj.default`, `\u0061`, `#x`, `#1` and a combining mark at both positions.
- Derive test and Rust lookup data from the specification. Keep Python's XID tables separate.

### Batch 9. Numbers

Specify `digits`, `decimal_integer`, `fraction`, `exponent`, `binary_integer`, `octal_integer`,
`hex_integer`, `legacy_integer`, `bigint` and `numeric_literal`. Keep a leading sign in the
parser. Track separator placement, base, BigInt suffix, leading-zero forms, exponent sign and
the boundary before an identifier. Cover `.5`, `1..x`, `1.e2`, `0xAB_CDn`, `08`, `1_`,
`0b2`, `1e+` and `1.0n`. Record exactly which legacy errors the scanner reports. Prove the
longest accepted span or the first malformed component without converting to floating point.

### Batch 10. String literals

Specify `string_literal`, `string_character`, `escape_sequence`, `hex_escape`,
`legacy_escape` and `line_continuation` for both delimiters. Exercise escaped quotes, CRLF,
NUL, line separators, isolated UTF-16 surrogate escapes, octal forms and malformed escapes.
Preserve raw bytes. Where a check needs the value, specify the relevant UTF-16 units and
prove the decoding bridge. A surrogate escape in a string differs from malformed UTF-8.
Test a directive prologue whose escaped spelling looks like `"use strict"`.

### Batch 11. Punctuation and contextual splits

Define `punctuator`, `optional_chain_punctuator`, `division_punctuator`, `type_open`,
`type_close` and `type_prefix`. Enumerate every punctuation kind and prefix collision in Lean.
Generate adjacent-pair probes. Check `?.` before a decimal digit, `...`, `=>`, `**=`,
`&&=`, `||=`, `??=`, `>>>=`, `>=` and `<<`. In type positions allow the requested one-byte
delimiter. Test nested closes adjacent to `=` and the splits in `let x:*=1` and `type X=??T`.
Prove every leftover byte is available to the following scan, including after failed lookahead.

### Batch 12. Regex boundaries

Implement `regexp_literal`, `regexp_body`, `regexp_class`, `regexp_escape` and `regexp_flags`.
Scan until an unescaped slash outside a class, reject an intervening line terminator and scan
the flag suffix. Test `/=x/` against division assignment, escaped slashes, `/[/]/`, `/[/`,
and the same suffix under different goals. Keep token extent distinct from validation of
pattern syntax and flags. Compare the [compiler's delimiter scan][regexscan] on nested sets.

[regexscan]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/scanner.ts#L2443-L2476

### Batch 13. Template literals and template types

Specify `no_substitution_template`, `template_head`, `template_middle`, `template_tail` and
`template_escape`. The parser chooses continuation at the closing brace of a substitution.
The next token spans that brace and the following text through the next delimiter. Preserve
raw spelling, invalid-escape flags and line endings. Pair tagged and untagged invalid escapes.
Test escaped `${`, nested templates, empty middles, comments and object literals inside holes,
unterminated substitutions and type placeholders. Prove braces belong to one token only.

### Batch 14. JSX lexical goals

Specify `jsx_identifier`, `jsx_text`, `jsx_attribute_string`, `jsx_delimiter` and transitions
back to expression scanning. Include hyphens, namespaced names, quotes, entities, raw
backslashes, multiline text, whitespace-only text, comment-like text, raw `>` and `}`.
Keep entities as spelled unless a specified check needs decoding. Test `<A> // </A>`,
`<A data-id="x" />` and `<A>{/*x*/}</A>`. No ordinary trivia scan may eat child text.
Prove returning from a container resumes at its first unconsumed byte.

### Batch 15. Close lexical coverage

Run every token kind at EOF, after trivia and before a competing prefix. Check every
legal mode switch and illegal transition. Prove the complete scanner theorem on all goals.
Run `make ts-scan` and the current file subset. Repeat whole-file trace comparisons after
the full parser lands. List any remaining syntax checks by owner, separate from scan errors.

## Phase 3. Fix the complete grammar in Lean

### Batch 16. Define the rule graph and its meaning

Before expanding the Rust slice, work through the productions in phases 4–9 **in Lean**.
The second pass through those batches implements and proves the Rust. Resolve cross-references
by finite rule IDs. Record context transitions, named alternative IDs, predicates and actions
even where the sketches below show only the common form. The notation `A | B` lists alternatives,
`?` is optional, `*` is repetition and quoted text stands for an exact terminal. Group names in
prose indicate families to expand into individual productions. The executable Lean definitions
are the authoritative grammar. Neither these sketches nor a Rust dispatch table defines it.

Define `Rule`, `Alternative`, `ResultKind`, the signatures of `Grammar.body` and `action`,
and the executable evaluator. Constrain actions to the successful alternative's child shape.
Use typed constructors or prove that a dynamic action is defined on every match. No fallback
value for an unexpected shape. Give lookahead explicit grammar edges so its dependencies
are inspectable. Reuse the slice as a test of the evaluator before filling the larger graph.

### Batch 17. Define the tree and freeze the comparison

Use a typed, recursive Lean tree for files, statements, expressions, bindings, declarations,
types, class and type members, import/export clauses and JSX. Keep names and punctuation as
ranges with the flags required by checks. Derive Rust record and enum declarations, field
visitors and dump layouts from the exported schema if needed. Keep actions handwritten.
Verify generated outputs by regeneration. Every Rust tag must map to exactly one meaning.

Exercise `a?.b!`, `type T = [x?: string]`, `[,,x,]`, an ambient overload, an empty JSX
attribute list and a whitespace-only child. Mutating a range, field order, list length, missing
child, optional token or modifier must fail the comparison. Record the projection for lists
and transparent compiler wrappers in the schema. Never discard an unexpected child.

### Batch 18. Define file and statement boundaries

```text
file           ::= source_element* EOF
source_element ::= declaration | statement | import_declaration | export_declaration
block          ::= "{" statement_list "}"
statement_list ::= statement_list_item*
terminator     ::= ";" | automatic_semicolon
```

Define `source_element` and `statement_list_item` with their actual TS lookaheads. Preserve
parseable misplaced declarations for the appropriate later check. Track directive prologues
at file and function entry. Specify source-based module detection, including import/export
forms and `import.meta`. Pin [the parser's second pass][modulepass]. Compare `await(x)` with
`await(x); export {}`. A later module indicator can change the first expression. Test a
declaration file separately. Prove that a second pass starts anew, preserves the file mode,
uses the final context and emits exactly one file trace.

[modulepass]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/parser.ts#L1968-L1973

### Batch 19. Define automatic semicolon insertion and restricted productions

List the allowed omitted terminator positions in Lean. Include EOF, before `}`, line breaks
when continuation fails, the `do … while` exception and explicit semicolons in `for` heads.
Decide continuation before inserting anything. Apply no-line-terminator guards to `return`,
`throw`, labels after `break` and `continue`, postfix updates, `yield*`, `async`, arrows
and non-null assertions. Treat line breaks in block comments identically. Model a missing
throw operand at a line break for the later check if the compiler produces that shape.

Pair `a\n(b)`, `a\n[b]`, `a\n/hi/g`, `a\n++b` and `return\nx` inside valid wrappers. Here
and below `\n` in an example denotes a physical newline. Test CRLF, LS and PS too. Prove
that implicit termination consumes zero bytes and that every completed enclosing list item
still advances. No invented token may change a source range.

### Batch 20. Prove reusable combinators and call discipline

Prove sequence, ordered choice, commitment, optional item, positive and negative lookahead,
bounded repetition, separated list, delimited list, fold and context restoration once.
Test empty, singleton, trailing separator, malformed middle and missing closer. Distinguish
`miss` before a commitment from an error after it. Prove the equivalence of a speculative
parse and its committed replay including diagnostics. Ensure repeated speculation is bounded
or measured. Even a terminating parser can take exponential time on ambiguous prefixes.

#### Complete the specification before batch 21

1. Fill the production bodies, guards, actions and check definitions for batches 22–74 in
   dependency groups. Start with names and literal leaves. Specify the mutually recursive
   expression, type, declaration and JSX families together by reference. Complete `file`
   and `check` last. During construction, restrict example evaluation to closed subgraphs.
2. Collect all call edges including lookahead and conditional type probes. Check reachability,
   nullability, precedence levels, same-position ranks, progress and coverage of lexical goals
   and file kinds. Prove the computed certificates against the evaluator.
3. Give each alternative a distinguishing example plus a full-file witness in the comparison
   suite. Exercise every mode-dependent choice both ways. Compare Lean against the compiler.
4. Empty `pending_spec.txt`. Record rule and alternative counts by group and the exact
   excluded categories. Reconcile all upstream branches before expanding the Rust parser.

### Batch 21. Connect every rule without claiming unfinished behavior

Generate dispatch enums from Lean IDs. In `parser/dispatch.rs` use explicit matches, no
callbacks. Keep a typed internal `Pending(rule)` result for unfinished alternatives. Propagate
it through negation, choice and optional parsing. Never convert pending work to an ordinary
miss. Use direct rule tests where a file would still reach a pending sibling. An exposed
stage entry selects a closed subset in both languages and has its own typed theorem. Retain
the full Lean grammar unmodified. At closure remove the temporary result, subset switches
and their dispatch arms. Require a proof for each actual translated function.

## Phase 4. Expressions and bindings

Implement the rule IDs below with the common proof and fixture procedure. Use
`parser/expression.rs` for the precedence ladder and the named sibling modules for other
families. The first call to a later group can be tested directly under its proved entry
conditions. Close a file witness as soon as the last dependency is available.

### Batch 22. Names and primary expressions in `primary.rs`

- `identifier_reference`, `binding_identifier`, `label_identifier` and `identifier_name`
  distinguish contextual words, escaped names and property names. Test `await` and `yield`
  in and out of enclosing functions, `x.class`, `let` as a name and a private name.
- `literal` handles null, booleans, numeric, BigInt, string and regex tokens. Give `this`,
  `super` and `import` the compiler's distinct node kinds and permitted continuations.
- `primary_expression` dispatches literals, references, grouping, object and array literals,
  function and class expressions, templates and mode-dependent JSX. Test `this`, `(a,b)`,
  `(x)` and a missing closer. Preserve every pair of explicit parentheses.

### Batch 23. Arrays and objects in `literal.rs`

```text
array_literal  ::= "[" array_elements? "]"
array_element  ::= assignment_expression | spread_element | elision
object_literal ::= "{" property_list? "}"
property       ::= property_assignment | shorthand | method | accessor | spread_assignment
property_name  ::= identifier_name | string | number | bigint | computed_name
computed_name  ::= "[" expression "]"
```

Define comma ownership explicitly. An elision consumes a separator. Preserve holes and
trailing commas separately. Test `[,,a,...b,]` and `({a, [k]: v, get x(){}, ...r})`.
Include async and generator methods, setters, shorthand defaults, literal `__proto__`,
missing values, and `[a,b]` versus `[(a,b)]` as computed names with `in` enabled. Prove
member order and spans. Preserve the comma expression for a potential later refusal.

### Batch 24. Binding patterns in `binding.rs`

Cover `binding_name`, `object_binding_pattern`, `array_binding_pattern`, `binding_element`,
`binding_property`, `rest_binding` and `initializer`. Separate a renamed key from the local
binding. Test `const {a: [b = 1,, ...r], [k]: x} = v` and rest followed by a comma.
Reuse the pattern rules for parameters, catch and loop bindings. Prove that an omitted
element, a default and a rest child have different meanings. Assignment targets come later.

### Batch 25. Template expressions in `template.rs`

`template_expression` combines a head and one or more `template_span` items, each an
expression plus middle or tail. A `tagged_template` may have type arguments. Allow comma
expressions in holes, nested tags, nested object braces and regex containing `}`. Parse the
same escape in a bare template and after a tag. Prove the final delimiter and interpolation
list correspond one for one, including empty raw pieces.

### Batch 26. Members, calls and constructors in `member.rs`

Build `member_expression`, `new_expression`, `call_expression`, `arguments`, `argument`,
`element_access`, `property_access`, `super_call`, `meta_property` and `import_call`.
Specify which suffix attaches to which constructor and when argument lists are absent.
Test `new C`, `new C()`, `new f().x(y)[i]`, `new new F()`, `super[k]`, `new.target`,
`import.meta`, `import("m", opts)` and `import.defer("m")`. Include spreads and trailing
commas. Prove the left fold preserves the base and each intermediate end position.

### Batch 27. Optional chains and non-null assertions

Add `optional_chain`, `optional_suffix`, `non_null_expression` and `left_hand_side`.
Retain each `?.` token and distinguish continuations from a fresh chain after parentheses.
Compare `a?.b.c` with `(a?.b).c`, `a?.[k]`, `f?.<T>(x)`, `a!.b`, `a?.b!.c` and
`a?.3:0`. Include `new a?.b()` and optional tagged templates in the diagnostic audit.
Prove a no-line-break assertion leaves a following unary `!` available on the next line.

### Batch 28. Type arguments in expressions

In `parser/type_arguments.rs` specify `type_arguments_in_expression`,
`can_follow_type_arguments` and `instantiation_expression`. Tentatively parse a whole list,
then test the following token and line break before committing. Cover `f<T>(x)`, `f<T>`,
`f<T> + q`, `a < b > c`, `f<<T>(x:T)=>T>(g)`, `new C<A<B>>()`, generic tags and malformed
nested angles. Prove rejected probes restore the original punctuation interpretation even
after splitting `<<` or `>>`. Compare the resulting node kinds and acceptance.

### Batch 29. Unary, update and exponentiation

- `update_expression` handles prefix and postfix `++` and `--`. Include `x\n++y`.
- `unary_expression` covers `delete`, `void`, `typeof`, unary `+ - ~ !`, `await_expression`
  and `type_assertion` in TS. Test `<const>x`, `<A<B>>x` and the TSX interpretation.
- `exponentiation_expression` groups `a ** b ** c` to the right. Distinguish `-a ** b`,
  `(-a) ** b` and `a ** -b` at the proper phase. Prove the special left operand restriction.

### Batch 30. Binary precedence and assertions

Give each row an explicit Lean fold and a Rust rule theorem. For each level test a chain
of three operands and both orders with its neighbor. Compare the intermediate spans.

```text
multiplicative   * / %
additive         + -
shift            << >> >>>
relational       < > <= >= instanceof in as satisfies
equality         == != === !==
bitwise_and      &
bitwise_xor      ^
bitwise_or       |
logical_and      &&
logical_or       || ??
```

Group `||` and `??` at the same precedence in the raw tree. Check disallowed unparenthesized
mixing later. Handle `#x in obj`, the no-`in` context of a `for` initializer, and `as`,
`as const` and `satisfies` with type operands and newline guards. Resume at the enclosing
precedence threshold after a type operand. Probe `x as T + y`, `a + b as T satisfies U`,
`a ?? b || c`, `a || b ?? c` and `(a ?? b) || c`.

### Batch 31. Conditional, assignment, comma and yield

```text
conditional_expression ::= binary ("?" assignment_expression ":" assignment_expression)?
assignment_expression  ::= arrow | yield_expression | conditional_expression assignment_tail?
assignment_tail        ::= assignment_operator assignment_expression
expression             ::= assignment_expression ("," assignment_expression)*
yield_expression       ::= "yield" (no_break "*"? assignment_expression)?
```

List `=` and every arithmetic, bitwise, shift, exponent, logical and nullish compound operator.
Test `a = b += c`, `a ? b in c : d` inside a loop, `yield* items` and `yield\nx`. Prove
right nesting of assignments and conditional tails, left nesting of comma, and correct
precedence when the operand may be an arrow. Compare parsed targets with the next batch.

### Batch 32. Cover grammar and assignment targets

Define `assignment_target`, `assignment_pattern`, `assignment_property`, `assignment_element`
and `rest_target` as syntax-directed interpretations of the expression tree where appropriate.
Keep the TypeScript node kinds for assignment patterns. Distinguish a binding declaration
from `({a: b = 1, ...r} = obj)`. Test `[a,,b] = xs`, `({x = 0})`, invalid compound targets,
parenthesized targets, optional chains and assignments through assertions. Prove validation
visits only target positions. An ordinary value in a default is not another target.

### Batch 33. Arrow functions in `arrow.rs`

Specify `arrow_function`, `async_arrow_head`, `single_parameter`, `parenthesized_head`,
`generic_arrow_head`, `return_annotation` and `concise_body`. Record the lookahead decision
for `async(x)`, `async x => x`, `(x = 1)`, `(x?: T): U => x!` and a generic arrow. A failed
head probe restores an ordinary parenthesized expression. Test `=>` after a line break,
a block versus a parenthesized object, `<T extends {}>`, `<T = U>`, `<const T,>` and nested
JSX bodies. Compare `cond ? (x) : y => y` to `cond ? (x): T => x : y`. Retry a conditional
whose middle operand consumed its separator as a return annotation. Prove the same source
can have different outcomes under TS and TSX contexts.

## Phase 5. Statements, functions and classes

### Batch 34. Statement dispatch and directives in `statement.rs`

Implement the file and block rules of batches 18–19, `statement`, `declaration`,
`empty_statement`, `expression_statement` and `directive_prologue`. Enumerate starts of
declarations and forbidden expression starts. Test `;`, `{}` versus `({})`, labels versus
object properties and a bare string before or after a non-directive. Prove exact consumption
through EOF and the strictness boundary for nested scopes. Recheck after module integration.

### Batch 35. Variable and resource declarations in `variable.rs`

Cover `variable_statement`, `declaration_list`, `variable_declaration`, `binding_name`,
`definite_assignment`, `initializer`, `using_declaration` and `await_using_declaration`.
Keep `var`, `let`, `const`, `using` and `await using` distinct. Test `let x!: T`, multiple
bindings, destructuring, `using(x)`, `using r = open()`, a newline after `await`, and a
missing initializer. Prove declaration lists stop at the right `in`, `of` or semicolon.

### Batch 36. Branches, labels and jumps

Implement `if_statement` with nearest-`else` binding, `labelled_statement`, `break_statement`,
`continue_statement`, `return_statement`, `throw_statement`, `debugger_statement` and
`with_statement`. Distinguish a label from a following identifier across a newline. Test a
nested `if` without braces, `return` followed by a multiline comment, and a newline after
`throw`. Preserve parseable invalid jumps for the later context checks.

### Batch 37. Loops in `iteration.rs`

```text
iteration_statement ::= while_statement | do_statement | for_statement
for_statement       ::= "for" "(" for_init? ";" expression? ";" expression? ")" statement
                      | "for" "(" for_binding "in" expression ")" statement
                      | "for" "await"? "(" for_binding "of" assignment_expression ")" statement
```

Specify `for_init` and `for_binding` with the no-`in` context, restoring `in` in parentheses,
nested functions and the consequent of a conditional. Cover `for (;;)`, `for (x in xs)`,
`for (using of xs)`, `for (using x of xs)`, `for await (const [k,v] of xs)`, invalid multiple
declarators and the terminator after `do {} while (p)`. Prove exactly one loop kind wins.

### Batch 38. Switch and exception handling in `control.rs`

Cover `switch_statement`, `case_block`, `case_clause`, `default_clause`, `try_statement`,
`catch_clause` and `finally_clause`. Keep clause order and empty bodies. Test fallthrough,
two defaults, optional catch binding, `catch ({x})`, `catch (e: unknown)`, a bare `try`
and a missing catch delimiter. Prove nested statement lists stop at their own boundaries.

### Batch 39. Parameters and signatures in `signature.rs`

Define `parameter_list`, `parameter`, `this_parameter`, `rest_parameter`, `parameter_property`,
`type_annotation`, `call_signature` and `signature_return`. Test a fake `this` parameter,
decorated and optional parameters, patterns with defaults, `...args: [T,U]`, a trailing
comma and `constructor(public readonly x: T)`. Preserve modifier order, `?` and initializer
separately. Prove signatures can share the parameter grammar without leaking body context.

### Batch 40. Functions and methods in `function.rs`

Implement `function_declaration`, `function_expression`, `function_body`, `method_declaration`,
`get_accessor` and `set_accessor`. Cover async, generator and async-generator combinations,
named and anonymous expressions, default exports, overload signatures, ambient forms and
actual bodies. Test `async\nfunction f(){}` and `async *[k]() { yield await x }` inside
an object. Prove flag changes for names, parameters, defaults and nested bodies individually.

### Batch 41. Modifiers, decorators and class heads in `class.rs`

- `modifier_list` and `decorator_list` preserve source order and interleaving. Specify
  `decorator_expression`, member/call chains and parenthesized expressions. Probe decorators
  before and after `export`, parameter decorators, and contextual names such as `static()`.
- `class_declaration`, `class_expression`, `heritage_clause` and `heritage_element` cover
  abstract and default classes, generics, `extends mixin(B)<T>` and `implements I, J`.
  Distinguish an object literal in a heritage expression from the class body. Prove the
  beginning of the class range includes its first modifier or decorator.

### Batch 42. Class elements and private names

In `class_member.rs` implement `class_body`, `class_element`, `constructor_declaration`,
`property_declaration`, `auto_accessor`, `static_block`, `semicolon_element` and class
index signatures. Reuse methods and accessors. Test `#x`, `static #x`, `accessor x: T`,
`override`, `declare`, abstract and optional members, definite assignment, computed fields,
an empty element and `static { this.x = 1 }`. Include consecutive fields split by line breaks
and a field initializer followed by `[key]`. Prove private identifiers and public properties
retain different tags and that static blocks establish their own control context.

## Phase 6. The TypeScript type grammar

Keep `Type` distinct from `Expression` in the specification. Share a production only where
its parameters and result kind agree. Every batch includes a positive type alias, a use in
a value declaration or expression, and a malformed neighbor. Run the same type after a JSX
component name where the production allows it.

### Batch 43. Type references and basic types in `type_primary.rs`

Implement `type`, `primary_type`, `keyword_type`, `this_type`, `literal_type`, `type_reference`,
`entity_name`, `qualified_name` and `parenthesized_type`. Enumerate `any`, `unknown`, `never`,
`void`, `undefined`, `object`, `symbol`, `string`, `number`, `bigint` and `boolean`.
Cover `null`, booleans, negative numeric and BigInt literals, strings and substitution-free
templates. Test `type X = any.Foo` against `type X = any`, `-1n` against `+1` and a missing
qualified name. Prove a keyword used as an identifier never becomes a primitive type node.

### Batch 44. Type parameters and arguments in `type_parameter.rs`

```text
type_parameters ::= "<" type_parameter ("," type_parameter)* ","? ">"
type_parameter  ::= variance_or_const* binding_identifier constraint? type_default?
constraint      ::= "extends" type
type_default    ::= "=" type
type_arguments  ::= "<" type ("," type)* ","? ">"
```

Specify permitted modifiers per owner. Test `interface F<in T, out U>`, `in out`,
`function f<const T extends A<B> = C>() {}`, required after defaulted parameters, empty
lists, newline before arguments, and `type X<T>=F<G<T>>`. Add the parser's alternative
expression field for `type A<T extends +1> = T`. Keep parseable invalid lists for the
check pass. Revisit expression probes and arrow guards with real type arguments.

### Batch 45. Operators, queries, arrays and indexed access

```text
type_operator   ::= ("keyof" | "unique" | "readonly") type_operator | infer_type | postfix_type
postfix_type    ::= primary_type ("[" type? "]")*
type_query      ::= "typeof" (entity_name type_arguments? | import_type_body)
```

Give `array_type` and `indexed_access_type` distinct nodes. Check the no-line-break rule
before `[`. Test `keyof T["x"][]`, `readonly [A, B]`, `unique symbol`, `typeof f<T>`,
`(A | B)[]` and nested indices. Prove the suffix fold and prefix nesting agree with Lean.
Check placement restrictions independently of whether a referenced name exists.

### Batch 46. Unions, intersections, conditional types and inference

```text
union_type        ::= "|"? intersection_type ("|" intersection_type)*
intersection_type ::= "&"? type_operator ("&" type_operator)*
conditional_type  ::= union_type ("extends" restricted_type "?" type ":" type)?
infer_type        ::= "infer" identifier ("extends" restricted_type)?
```

Specify when conditional types are disallowed and when parentheses re-enable them. Include
leading separators, function types in unions, `A extends B ? C : D extends E ? F : G`,
`T extends [infer U extends string] ? U : never` and competing `?` tokens. Test a newline
before `extends`. Prove constrained inference cannot steal the surrounding conditional.

### Batch 47. Tuples in `tuple.rs`

Cover `tuple_type`, `tuple_element`, `named_tuple_member`, `optional_type` and `rest_type`.
Distinguish `[T?, ...U[]]` from `[x?: T, ...rest: U[]]`. Include mixed named and unnamed
entries, variadic elements in the middle, readonly tuples, empty and trailing lists, an
optional element after a rest, and labels misplacing `?` or `...`. Prove a tuple marker
attaches to the correct element. Test competing conditional and JSDoc-style uses of `?`.

### Batch 48. Callable types and predicates in `type_signature.rs`

Implement `function_type`, `constructor_type`, `type_predicate`, `asserts_predicate` and
`type_or_predicate`. Reuse type parameters and signatures with the proper return delimiter.
Cover `<T>(x:T) => T`, `abstract new <T>(x:T) => C<T>`, `(x:T) => x is U`,
`asserts x`, `asserts this is Ready` and `asserts` as a name. Test a missing arrow, a
line break before `is` and a grouped type versus a parameter list. Prove the selection guard
for bare `x is T` in return types. Include `type P = this is T` and `type Q = asserts x`
as general type starts and check illegal placement separately.

### Batch 49. Object types and type members in `type_member.rs`

Specify `type_literal`, `type_member_list`, `property_signature`, `method_signature`,
`call_signature_member`, `construct_signature`, `index_signature` and accessor signatures.
Distinguish a computed property, index parameter and mapped binder after `[`. Support
comma, semicolon and permitted implicit separators. Test `{ readonly [k: string]: T }`,
`{ [Symbol.iterator](): I; new(): C; (): V }` and adjacent members separated only by
a newline. Prove each member consumes exactly its own separator.

### Batch 50. Mapped types in `mapped.rs`

```text
mapped_type ::= "{" readonly_modifier? "[" identifier "in" type remap? "]"
                optional_modifier? (":" type)? member_terminator extra_members? "}"
remap       ::= "as" type
```

Define `readonly_modifier` and `optional_modifier` with optional plus/minus polarity.
Test `{ -readonly [K in keyof T as Exclude<K, X>]+?: T[K] }`, a template remap,
missing `in`, and a second ordinary member. Preserve any extra members accepted by the
parser for the later grammar check. Prove the binder and remap remain separate fields.

### Batch 51. Import types and template literal types in `type_literal.rs`

Implement `import_type`, `import_type_body`, `import_type_attributes`, `template_literal_type`
and `template_type_span`. Exercise `typeof import("m").f`, a qualified generic import,
`import("m", { with: { type: "json" } }).X` and a malformed options object.
Compare a generic template with nested substitutions in type and expression positions.

```ts
type Key<T extends string> = `on${Capitalize<T>}${"" | "Once"}`
type Parts<S> = S extends `${infer H}/${infer R}` ? [H, ...Parts<R>] : [S]
```

Prove each interpolation calls the type grammar and resumes at its matched brace.
Do not attempt to evaluate the resulting type or expand recursive aliases.

### Batch 52. Reachable compatibility syntax and type audit

Audit [non-array type starts][typestart], including prefix and postfix `?` and `!`, `*`,
function-style types and other JSDoc-like nodes recognized in TS files. For each, specify
the parsed tree and the later source-local refusal when applicable. Test `let x:*=1`,
`type X = ??T`, `type X = function(x: number): void` and a legal optional tuple element.
Compare every type node and every parser context consuming a type against `sources.tsv`.
Close all type grammar obligations and rerun the nested expression and TSX probes.

[typestart]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/parser.ts#L4514-L4656

## Phase 7. Declarations and modules

### Batch 53. Type aliases and interfaces in `declaration.rs`

```text
type_alias_declaration ::= modifiers? "type" name type_parameters? "=" type terminator
interface_declaration  ::= modifiers? "interface" name type_parameters? heritage* type_literal
```

Preserve the interface's own member list. Give the unqualified `intrinsic` alias body
its special action. Compare `type X = intrinsic` with `let x: intrinsic`. Test `type`
and `interface` as ordinary names where permitted, newlines after the keyword,
multiple base types, an illegal heritage clause and a malformed alias. Prove declaration
dispatch rolls back without consuming a contextual word on a failed prefix.

### Batch 54. Enums and namespaces in `namespace.rs`

Cover `enum_declaration`, `enum_member`, `module_declaration`, `namespace_body`,
`module_block`, `ambient_module` and `global_augmentation`. Include `const enum`,
quoted and computed names, initializers, trailing commas, `namespace A.B.C {}`,
`module M {}`, `declare module "*.css"`, `declare global`, nested exports and an absent
ambient body. Prove dotted segments create the right nested declarations with their own spans.

### Batch 55. Static imports in `import.rs`

```text
import_declaration ::= "import" (import_clause "from")? module_specifier attributes? terminator
import_clause      ::= phase? (default_binding ("," named_bindings)? | named_bindings)
named_bindings     ::= namespace_import | named_imports
import_specifier   ::= type_modifier? module_export_name ("as" binding_identifier)?
```

Give `phase` explicit type-only and deferred forms with their grammar restrictions.
Test side effects, `import type from "m"`, `import type {X} from "m"`, string aliases,
`import {type as X, type Y} from "m"`, empty lists and `import defer * as ns from "m"`.
Distinguish dynamic import and meta properties. Prove both clause and per-specifier
type-only flags, especially where `type` or `as` is itself a name.

### Batch 56. Exports in `export.rs`

Specify `export_declaration`, `export_clause`, `named_exports`, `namespace_export`,
`export_specifier`, `export_default`, `exported_declaration` and `module_export_name`.
Test local lists, empty `export {}`, default expressions, anonymous class/function defaults,
type-only exports, `export type * as N from "m"`, star re-exports, string names and
`export {type as T}`. Prove that a default declaration and an expression export have
different shapes and that re-export attributes attach to the module clause.

### Batch 57. TypeScript module forms and attributes

- `import_equals_declaration`, `module_reference`, `external_module_reference`,
  `export_assignment` and `namespace_export_declaration` cover `import A = B.C`,
  `export import A = require("m")`, `export = value` and `export as namespace Lib`.
- `import_attributes`, `attribute_entry` and `assert_clause` cover current and legacy
  spellings, quoted keys, trailing commas, duplicate keys and invalid values. Compare
  `with` and `assert` before and after a line break for imports and re-exports. Reuse the
  right subset in import types. A dynamic import's second argument remains an expression.
- Prove attribute key ranges and clause tokens survive projection. Check extension-specific
  restrictions on the actual filename, independently of resolution.

### Batch 58. Ambient files and declaration contexts

In `parser/ambient.rs` thread ambient state through declarations, namespaces, class members,
overloads and augmentations. Compare the same bytes under all declaration suffixes and
ordinary modes. Include `declare const x = 1`, `declare const x = 1 + 1`, `let x: number`,
an implementation body, a top-level statement and a UMD declaration. Record the exact phase
for each restriction. Prove ambient and module state are restored on exit from a nested body.

### Batch 59. Resolve file context and directives

Finish `external_module_indicator`, `source_file` and `reparse_module`. Test a module marker
after possible await, a nested dynamic import alone, `import.meta` and an ambient file.
Check both outputs when a speculative first pass contains diagnostics. Add `pragma`,
`reference_directive` and `amd_directive` for leading comments that can produce parser
diagnostics, including a malformed triple-slash reference and duplicate AMD module names.
Keep directive comments in the token trace. A directive requests no I/O. Prove exactly the
selected pass contributes nodes reachable from the root and the final diagnostic.

## Phase 8. TSX

Run the following batches against both modes. Keep a non-JSX TS file for each shared prefix.
Use `parser/jsx.rs` and `parser/jsx/`, with separate Lean modules for names, attributes,
children, elements and disambiguation. Test a component tree inside a template substitution,
a JSX element inside an attribute and a generic arrow returning JSX.

### Batch 60. Names and tag boundaries

```text
jsx_tag_name        ::= "this" | jsx_identifier | jsx_namespaced_name | jsx_member_name
jsx_namespaced_name ::= jsx_identifier ":" jsx_identifier
jsx_member_name     ::= (jsx_identifier | "this") ("." identifier_name)+
jsx_attribute_name  ::= jsx_identifier | jsx_namespaced_name
```

Test `<my-tag/>`, `<A.my-tag/>`, `<UI.Form.Input/>`, `<this/>`, `<this.C/>` and
`<svg:path xml:lang="en"/>`. Include keyword-like names and hyphenated attributes. Prove name
segments, punctuation and case-sensitive comparison come from the right source spans.
Classifying an intrinsic element versus a value-based component belongs to type checking.

### Batch 61. Open, close, self-closing and generic tags

```text
jsx_opening_element      ::= "<" jsx_tag_name type_arguments? jsx_attributes ">"
jsx_self_closing_element ::= "<" jsx_tag_name type_arguments? jsx_attributes "/" ">"
jsx_closing_element      ::= "</" jsx_tag_name ">"
```

Handle generic type arguments immediately after a tag name, before attributes. Test
`<C<A<B>> value={v} />`, `<C<T>></C>`, a space before `/>` and illegal type parameters
on a closing tag. Prove `>` closing a type leaves the tag delimiter untouched. Ensure
finishing a nested tag resumes the enclosing mode, including inside an ordinary expression.

### Batch 62. Attributes and initializers

```text
jsx_attributes ::= (jsx_attribute | jsx_spread_attribute)*
jsx_attribute  ::= jsx_attribute_name ("=" jsx_attribute_value)?
jsx_attribute_value ::= jsx_attribute_string | jsx_expression | jsx_element | jsx_fragment
jsx_spread_attribute ::= "{" "..." expression "}"
```

Test boolean, quoted, multiline, expression and nested-element values, a spread followed by
an override, `<A {...x,y}/>`, `<A p={}/>`, `<A p p/>` and a missing operand. Preserve order
and distinguish absent initializer, empty container and empty string. Prove a spread in
attributes uses the attribute node kind. Duplicate names are a separate checked case.

### Batch 63. Children, containers and text

Define `jsx_children`, `jsx_child`, `jsx_expression` and `jsx_spread_child`. Enter ordinary
TS expressions inside braces and return to text only at the matching brace. Test bare
whitespace, entities, multiline and astral text, `<A>{}</A>`, comment-only containers,
`<A>{...xs}</A>`, a conditional with two child elements and an object containing a regex.
Prove every child advances, even an empty expression with braces. Compare raw JSX text
ranges without trimming or joining across a container.

### Batch 64. Elements, fragments and matching

```text
jsx_element  ::= jsx_opening_element jsx_children jsx_closing_element
               | jsx_self_closing_element
jsx_fragment ::= "<" ">" jsx_children "</" ">"
```

Compare names at corresponding nesting depths. Test `<><A/><B/></>`, `<A><A/></A>`,
`<UI.A></UI.B>`, `<A></a>`, `<A><B></A>`, fragment/tag mismatch, end of file in a child
and adjacent root elements. Identify parser errors even when the compiler inserts a closer.
Prove pairing, containment, child order and the enclosing expression's final position.

### Batch 65. Close the TS and TSX ambiguity matrix

Run each row as a complete file in both modes. Classify parser and check results separately
for `.mts` and `.cts`. Add whitespace, newline, comment and truncated variants at each
decision point. Compare committed token boundaries as well as root node kinds.

```tsx
const a = <T>x
const b = <T>(x: T) => x
const c = <T,>(x: T) => x
const d = <T extends {}>(x: T) => <C<T> value={x}/>
const e = async <T,>(x: T) => <>{x}</>
const f = a < b > c
const g = f<T>(x)
const h = <C value={<D/>}>{x ? <A/> : <B/>}</C>
```

With the initial probe settings, the raw compiler parser returned these results. The
declaration and extension checks run separately. Each letter refers to one line above.

| Lines | TS, MTS and CTS | TSX |
|---|---|---|
| a, b | Type assertion and generic arrow respectively | Parse errors |
| c | Generic arrow | Generic arrow |
| d, e | Parse errors in the JSX bodies | Generic arrows returning JSX |
| f, g | Binary comparisons and a generic call | Same shapes |
| h | Parse error | Nested JSX |

Prove the disambiguation lemma by case analysis on file mode, first tokens and the result
of each guarded lookahead. Include a failed generic probe followed by a successful JSX parse
and a failed type argument probe followed by a relational expression. Benchmark increasing
sequences of unclosed `<` and nested generic arrows. Recheck the slice examples unchanged.

## Phase 9. Syntax checks after parsing

### Batch 66. Inventory the checks and prove the traversal

Review [the checker][checker], the [binder][binder], deferred scanner diagnostics and early
errors from [ECMA-262][es]. Enumerate the source-local conditions in `sources.tsv` with
file modes, required context, trigger, responsible stage and relevant compiler diagnostics.
For conditions the compiler leaves to type checking, explain which semantic input would be
needed. Avoid a catch-all exclusion for a whole compiler function. Include every grammar
alternative in the earlier Lean inventory pass, even if its check executes only here.

Write `Spec.TypeScript.Checks` over the pure file and source. Define deterministic first
error order by byte position, then a fixed check priority for ties. Verify a Rust traversal
over reachable nodes with explicit frames, checked bounds and context enter/leave events.
If a single pass cannot know a later fact, collect it first. Prove the resulting minimum
equals the Lean minimum. Make error offset and class part of the check result. The compiler's
message order and text are diagnostic aids only.

[binder]: https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/binder.ts

A check fixture needs a single isolated cause, a valid near-miss and a Lean example. Probe
the later diagnostic on that node in a controlled Program. Exclude suppression directives
from these probes. Separately test that a preceding suppression cannot alter seedbed syntax.
Use these pairs to bootstrap the stage tests. Numbers identify the relevant diagnostic
observed in 6.0.3. Check its phase and affected syntax as well. Other diagnostics may
coexist, such as a missing binding for `A` in a JSX fixture.

| Source | Parse | Later decision |
|---|---|---|
| `const x = ;` | Refuse (1109) | No tree to check |
| `const x;` in ordinary TS | Accept | Missing initializer (1155) |
| `const x: string = 1` | Accept | Pass despite type mismatch (2322) |
| `throw\nx` | Accept with a missing operand | Reject line break (1142) |
| `<A></B>` | Refuse in TSX (17002) | No tree to check |
| `<A p p/>` | Accept in TSX | Duplicate attribute (17001) |
| `<A p={}/>` | Accept in TSX | Empty attribute expression (17000) |
| `<A>{}</A>` | Accept in TSX | Pass |
| `let x: number` in `.d.ts` | Accept | Missing declaration modifier (1046) |
| `const r = /[/` | Refuse (1161) | No tree to check |
| `const r = /(/` | Accept | Unclosed group (1005) |
| `const f = <T>(x:T)=>x` in `.cts` | Accept | Ambiguous arrow head (7060) |
| `const x = <T>y` in `.mts` | Accept | Angle assertion (7059) |

### Batch 67. Context, statements and strictness

Implement `check_directives`, `check_strict_names`, `check_control_flow`, `check_labels`,
`check_loop_head`, `check_switch` and `check_throw`. Carry strictness, enclosing functions,
loops, switches, active labels, classes and static blocks. Include strict-mode `with`,
restricted bindings, legacy escapes, duplicate labels, continue to a non-loop, top-level
return, cross-function jumps, duplicate defaults and invalid `for await` placement.
Test the same subtree under two contexts. Prove each exit restores the enclosing context.

### Batch 68. Expressions, patterns and declarations

Implement checks for assignment and update targets, cover-initialized names, optional chains,
mixed coalescing, exponentiation operands, spread/rest, variable lists and resource bindings.
Include invalid `super`, `new.target`, private-name positions, comma placement, destructuring
without initialization and invalid definite assignment. Test expression versus pattern
interpretations of the same syntax. Contrast duplicate object properties in `{x:1,x:2}`
with `const {x:a,x:b} = o` and a valid getter/setter pair. Include accessor conflicts.
For each case, identify whether the parser already refused it or the check must inspect
the finished tree.

### Batch 69. Functions, classes, modifiers and decorators

Cover parameter order, rest position and initializer, `this` parameter restrictions,
get/set arity, constructor-only parameter properties, method bodies, static blocks, class
heritage and modifier order, duplicates and incompatible pairs. Inventory decorator positions,
both export orders and standard versus legacy syntax accepted by the pinned profile.
Include class-private declaration restrictions that require only the enclosing class.
Exclude type compatibility of accessors, decorator signatures and actual override resolution.

### Batch 70. Types, ambient declarations, modules and TSX

- Check type parameter ordering, variance and `const` placement, empty lists, tuples, mapped
  members, index signatures, predicates and type operators. Keep type-dependent validation
  such as computing the denotation of a conditional type out of this pass.
- Check ambient initializers, implementations, missing top-level modifiers, declaration-only
  forms, module placement, clause combinations, aliases and attribute restrictions. Test
  `<T>x` and `<T>(x:T)=>x` in `.mts` and `.cts` with their later restrictions.
- Check duplicate JSX attributes, empty expression attributes and comma restrictions.
  Compare `<A>{x,y}</A>` and `<A p={x,y}/>` with grouped `{(x,y)}` and `<A {...x,y}/>`.
  Test a duplicate in a nested child and a spread between named attributes. Checking the
  type of a spread child requires the type checker and stays outside the grammar.

### Batch 71. Regular expression patterns

Use the [ECMAScript pattern grammar][pattern] and [TypeScript's regex checks][regexchecks].
Preserve the accepted literal span from batch 12. Parse a separate bounded view of its body
and flags. No regex engine is needed. Match the pinned dialect's syntax and early errors,
including legacy behavior, and document any differences from ECMA-262.

```text
pattern     ::= disjunction
disjunction ::= alternative ("|" alternative)*
alternative ::= term*
term        ::= assertion | atom quantifier?
quantifier  ::= quantifier_prefix "?"?
```

Expand anchors, boundaries, lookaround, capturing and noncapturing groups, named groups,
scoped modifiers, dot, escaped atoms, character classes and every quantifier. Include the
legacy quantified lookahead cases. Check missing parentheses, trailing escapes, empty
alternatives, ranges and bounded counts without overflowing numeric accumulation. Prove
progress on terms even though alternatives may be empty.

[pattern]: https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-patterns
[regexchecks]: https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-5.html

### Batch 72. Regex flags, escapes and references

Inventory `d g i m s u v y`, unknown and duplicate flags, `u`/`v` exclusion and inline
modifier scopes. Select Unicode, Unicode sets or legacy interpretation before parsing the
body. Expand character, control, decimal, identity, property and named escapes. Collect
captures for forward and backward references, duplicate names across disjoint alternatives
and group-name validation. Test `/a/gg`, `/a/uv`, `/a/z`, `/(?<x>a)\k<x>/u` and references
with no group. Check actual compiler behavior for each legacy case. Prove the collection
pass and every error use byte positions inside the original literal.

### Batch 73. Regex classes and Unicode sets

Cover inverted and empty classes, class escapes, ranges, class set operands, nested classes,
intersection, subtraction, reserved double punctuators, string disjunctions and property
escapes including properties of strings. Exercise `/[z-a]/`, `/[\p{Letter}&&\p{ASCII}]/v`,
`/[[a-z]--[aeiou]]/v` and `/[\q{ab|cd}]/v`. Pin the data behind accepted property names.
Prove the validator never consumes the enclosing slash. Separate parsing a pattern from
matching it against text. Recheck all regex fixtures after changing delimiter handling.

### Batch 74. Compose the check pass

For every inventoried check prove `check_<name>_spec` and register a typed witness. Extend
`Means` first for any missing field. Prove context propagation, traversal termination,
agreement on the first failure, and `check_correct`. Add multi-error fixtures whose tree
order and byte order differ. Include a file with many speculative nodes and a clean
reachable tree. Run `make ts-checks`, then all raw-parser suites to catch phase drift.

## Phase 10. Close the grammar and measure it

### Batch 75. Prove the final entry points

1. Recompute the graph over every mode, guard and scanner entry. Reconcile all source rows
   with the Lean inventory, Rust functions, typed theorems and alternative witnesses.
   Remove every temporary pending path, stub and subset parameter. Require all three pending
   files to exist and be empty. Report unreachable productions as errors.
2. Instantiate `AllSpec` at the full grammar. Prove the file and limit statements directly
   against the translated public entry point, then compose `parse_checked_correct`. Include
   lexical errors, syntax refusals, empty files, source-size checks and exhausted probes.
   Show how a budget within the machine bounds suffices for the stated input class.
3. Build the specification independently, then the translated library and proof library.
   Check the dependencies of all headline results for unexpected axioms. Verify a change
   to one guard breaks the corresponding proof or example. Confirm the Python theorems
   and generation checks remain enforced.

### Batch 76. Differential fixtures and corpora

Run the following tiers. Pin versions, hashes, inclusion rules and file counts for every
reproducible corpus. Keep large external checkouts out of git. Record counts by suffix and
separate matched trees, shared parser refusals, check refusals, deliberate differences,
resource limits, unknown features, adapter failures and unexplained mismatches.

| Tier | Inputs and purpose |
|---|---|
| Per commit | All tracked fixtures and a small deterministic cross-product of mode switches. |
| Declarations | Every `lib*.d.ts` in the pinned package plus real `.d.mts` and `.d.cts` fixtures. |
| Compiler | Pinned compiler sources and TS/TSX parser and conformance cases. |
| ECMAScript | Selected syntax cases from [Test262][test262] classified for the TS dialect. |
| Projects | Pinned TS and TSX projects using JSX, decorators, generics and declarations. |
| Local smoke | Read-only `corpus/ts/` if available. Report missing local data explicitly. |

[test262]: https://github.com/tc39/test262

Extract virtual files from compiler tests using their filename and option directives. Keep
the original case ID, account for every virtual file and report incompatible profiles.
Use parser diagnostics and trees for bulk parity. A missing later compiler diagnostic on
arbitrary input is inconclusive because of suppression and earlier errors. Use the focused
fixtures in batch 66 to classify each later refusal.
Reparse with the pinned adapter. A test may have expected type errors and valid syntax.
Never execute Test262 or project code. Include a reproducible TSX corpus even when the local
folder is absent.

#### Starting corpus measurements

On 2026-12-19 I ran TS 6.0.3 with the batch 3 parse settings. Both sets had zero parse
diagnostics. Counting distinct non-token kinds with `ts.forEachChild` gave the following
results. These measurements describe the available inputs. Seedbed has no TS parser yet.

| Input | Files | Distinct node kinds | Useful coverage |
|---|---|---|---|
| `corpus/ts/` | 32 TS and 59 TSX | 74 | 56 files with JSX, no declaration files |
| Package `lib/lib*.d.ts` | 108 | 53 | 3,784,758 bytes of declarations |

The local files have no mapped types, conditional types, class static blocks or namespaced
JSX nodes. Add dedicated fixtures for these even if the entire local corpus passes.

### Batch 77. Generate counterexamples and stress inputs

Generate bounded derivations from the Lean grammar, varying context and lexical goal.
Record seed, derivation and mode. Mutate delimiters, replace whitespace by a newline or
comment, truncate at each boundary, swap TS and TSX and change one contextual word. Run all
three implementations. Minimize each disagreement while preserving phase and file kind.
Land a permanent reproducer with the fix and repaired proof.

Stress deeply nested types, conditionals, calls, arrays, templates inside JSX, arrow heads,
regex groups, missing closers and long flat lists. Measure successful and failing cases at
geometric sizes. Compare large cases without exhausting the oracle's call stack in the
dumper. Treat a compiler crash as missing evidence. Never count it as a shared rejection.

### Batch 78. Validate resource bounds and throughput

Measure on a 2 MiB spawned thread in debug and release builds. Sweep depth in a separate
process and record the smallest safe stack for the deepest accepted shape. Include the code
path that fails one level later. Aim to keep at least half the default stack free, as for
Python. Set the default depth from measured bytes per unit. Test both sides of each cap
without huge allocations by exercising checked boundary helpers.

Measure bytes per second for parse and checked parse, peak arena and trace sizes, retry
counts, cache cost if present, and RSS. Use the same accepted bytes and warmed processes for
Rust and `createSourceFile`. Separate startup, I/O, comparison and tree serialization.
Report median and spread, tool versions, hardware and corpus identities. Preserve Python
benchmarks. Any optimization requires fresh translation and the same agreement theorems.

### Batch 79. Run the release audit

Add `make ts-corpus`, `make ts-stress`, `make ts-bench` and `make ts-complete`. Let the
last target require complete coverage, fixture success, the pinned corpora and deterministic
stress cases. Keep timing and large downloads outside the ordinary hook. Rehearse from a
clean checkout with the documented tool bootstrap. These are the intended commands after
implementation.

```sh
make tools
make ts-tools
make ts-grammar
make ts-scan
make ts-ast ONLY=arrow/arrow_function
make ts-checks
make ts-limits
make verify-ts
make check
make ts-complete
make ts-bench
```

Fail completion on any unexplained difference, unclassified syntax kind, missing corpus,
untested alternative, unknown result, skipped required case or ordinary in-scope file lost
to a resource limit. Keep deliberate differences named, counted and tested. If one is an
unimplemented in-scope feature, reopen its batch. A documented gap does not finish it.

### Batch 80. Record the evidence in the repository

Update `AGENTS.md` with the public API, syntax profile, rule and proof templates, current
coverage counts, source correspondence, tested compiler differences, resource bounds and
benchmarks. Include cold and warm verification time, generated and handwritten line counts,
largest recursive groups and representative proof costs. Record what follows from Lean,
what is supported by differential testing and what remains outside the model.

The result is ready when a fresh checkout can regenerate both translations, check every
declared production and theorem, reproduce the comparisons and pass `make check`. The final
claim is precise. For the documented file modes and bounds, the translated Rust implements
the full executable Lean grammar and its source-local checks. Compiler parity is measured
on the recorded inputs.
