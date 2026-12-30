# JavaScript and JSX in the verified parser

The target is the syntax and source-local early errors of
[ECMA-262 (2026)](https://tc39.es/ecma262/2026/) and the
[JSX grammar](https://github.com/react/jsx/blob/main/spec.emu).
Track evidence in the [coverage report](2026-12-29-javascript-coverage.md).

## Public boundary

Keep the implementation in `seedbed_typescript` so that the existing dependency-free
crate, translation, grammar and driver proofs cover the new code. Expose a distinct
JavaScript API. Keep the TypeScript entry points and their exact suffix set.
Use UTF-8 bytes for source and half-open byte ranges for all results.

| File | Source type | JSX |
|---|---|---|
| `.js` | Caller selects Script or Module | No |
| `.mjs` | Module | No |
| `.cjs` | Script | No |
| `.jsx` | Caller selects Script or Module | Yes |

These are host conventions. The caller supplies the package or embedding decision
for ambiguous names. The parser reads no package files and inserts no CommonJS
wrapper. A module is strict and permits top-level await even without imports.
An explicit Script stays a script when it contains an invalid static import.
See [strict mode](https://tc39.es/ecma262/2026/#sec-strict-mode-code) and
[scripts and modules](https://tc39.es/ecma262/2026/#sec-ecmascript-language-scripts-and-modules).

## Checkpoints

Each change starts with an executable Lean definition and distinguishing examples.
For each implementation, translate the real Rust, prove the result under the
existing resource bounds and register the witness. Test the changed and preserved
paths together. Keep the four stages separate in the report.

1. Define file selection, prove disjointness with all TypeScript filenames and
   test both separators, UTF-8, letter case and suffix near misses. Connect Rust
   to this definition and check malformed byte paths.
2. Share expression productions while disabling speculative type arguments in
   JavaScript. Prove the existing TS and TSX results unchanged. Compare
   `f<T>(x)` with `(f < T) > (x)`, shifts, optional calls, generic arrows and
   JSX tags. Cover lookahead, rollback, caches and nested contexts.
3. Reject annotations and type-only imports alongside valid uses of `type` as a
   name. Extend the inventory to assertions, signatures, modifiers, type
   parameters, declarations and module forms. Check both the offending node
   and its range. Avoid inferring syntax from isolated keyword spellings.
4. Prove the file entry from UTF-8 validation through EOF, including empty input,
   trailing trivia, error offsets, depth and capacity. Exercise both source
   types, strict directives, imports, exports, dynamic import and top-level await.
5. Audit the shared lexical goals and productions against clauses 11–16, 22.2
   and Annex B. Include escapes, regex versus division, templates, destructuring,
   restricted line breaks, semicolon insertion, async and generator contexts,
   classes, private names, resource declarations and JSX containers.
6. Inventory early errors separately from grammar refusals and semantic errors.
   Prove traversal and first-diagnostic selection by byte start, then check
   priority, retaining the first visit on ties. Cover bound names, assignment
   targets, strictness, directives, flow, functions, classes and modules.
   Type inference, external module resolution and evaluation are outside parsing.
7. Tie the JavaScript inventories, fixtures and proofs to the existing generation,
   verification and check targets. Require accepted and rejected examples and
   report shared, changed and excluded alternatives explicitly. Run stress cases
   around resource limits and confirm the existing TS and TSX suites still pass.
8. Reconcile standards tests, compiler comparisons and project corpora. Measure
   memory and throughput. Recheck the integrated candidate after changes to main.

## Evidence and comparisons

The [TypeScript plan](2026-12-19-full-typescript-grammar.md) defines the tree,
trace and proof conventions. Compare every reachable field, committed token and
goal through EOF. Convert compiler UTF-16 offsets to UTF-8 before comparison.
Inspect parser diagnostics before later syntactic diagnostics. Record semantic
reports separately. Classify resource failures and adapter errors independently.

Use the [pinned compiler](../tools/typescript/package.json) at 6.0.3 in its JS
and JSX modes. Repeat targeted cases with 5.9.3 from the
[Rattle experiments](../rattle/javascript/README.md) in isolated test tooling.
Compare symbolic kinds and phases across versions. In particular, account for
compiler JSX extensions in plain JS and for recovered trees with syntax errors.
Keep both compilers and Rattle outside the production dependency graph.

Pin a [test262](https://github.com/tc39/test262/blob/main/INTERPRETING.md)
revision. Retain case IDs, feature metadata, Script and Module goals and strict
variants. Require parse-phase negatives to fail before execution. Resolution
and runtime negatives must still parse. Record proposals separately. Never run
corpus code. Reduce and track disagreements with the exact bytes and goal.

Use RxJS 7.8.2 ESM and CommonJS distributions, another JavaScript project and
a JSX project. Record versions, hashes, inclusion rules, accepted bytes, counts
and unresolved differences. Compare warmed release binaries on the same host
and inputs. Include destruction, separate startup, I/O and serialization, and
report median, spread, peak RSS, hardware, parallelism and load. Keep large
downloads and benchmarks outside the commit hook.
