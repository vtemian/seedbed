# JavaScript and JSX coverage

Follow the [roadmap](2026-12-29-javascript-roadmap.md). The columns distinguish
the Lean definition, the Rust operation, proof of its Charon and Aeneas translation,
and executable evidence. An open cell has no JavaScript evidence yet. Existing
TypeScript coverage alone does not close it.

| Area | Specified | Rust | Translation proof | Tested |
|---|---|---|---|---|
| Filename suffix | `FileKind.ofName`, `ofBytes` | `of_name` | `javascript_of_name_spec` | Eleven Lean examples and Rust suffix, separator and malformed UTF-8 cases |
| Script or Module | `FileKind.sourceType` | `FileKind::source_type` | `javascript_source_type_spec` | Both defaults for all four kinds in Lean and Rust |
| JSX scanner mode | `FileKind.scannerMode` | `FileKind::scanner_mode` | `javascript_scanner_mode_spec` | All four kinds in Lean and Rust |
| Expression angles and JSX type arguments | `JavaScript.grammar`, `angle_miss` | Driver guards | `javascript_comparisons_spec`, `typescript_call_spec` | Lean and Rust trees, byte spans, lexical goals, shifts, optional calls and JSX |
| Generic arrow lookahead | `arrowForm`, `grammar_arrow` | `arrow::candidate` | `run_incremental_arrow_choices`, `delimited_spec` | Array commas, JSX attributes, ordinary and generic arrows, TSX offsets |
| Incremental reader | `Full.Read.run`, `driver_run` | `javascript::probe_incremental` | `javascript_probe_spec` | Both scanner modes and source types, lookahead errors, depth before miss |
| Required type operands | `typed_miss`, `binding_error` | Type entry guard | `javascript_typed_miss_spec`, `javascript_binding_error_spec` | Annotations, assertions, alias, conditional arrows and UTF-8 offsets |
| Type-only ES module imports and exports | `ModuleSyntax.read`, `clean`, `minimum`, `cursor` | `module_syntax::run` | `javascript_module_run_spec` | Lean and Rust for eight forms, ordinary names, UTF-8 ranges and competing errors. Lean for TS/TSX and Rust for capacity |
| Checked file with type-only module restrictions | `finishChecked`, `import_result` | `checked::read` | `javascript_read_spec`, `javascript_import_type_spec` | Parse precedence, preserved trace, type-only import at the traversal bound, TS and TSX acceptance |
| Other TypeScript exclusions | Open | Open | Open | Open |
| Lexical goals and Annex B | Open | Open | Open | Open |
| Expressions, patterns and JSX | Open | Open | Open | Open |
| Statements, functions and classes | Open | Open | Open | Open |
| Raw file, await context and EOF | `parseFile`, `parse_replay`, `fuel_enough`, `parse_outcome` | `javascript::parse_source_file` | `javascript_parse_source_file_spec`, `javascript_file_view_spec`, `javascript_sufficient_depth_spec` | Lean and Rust for all suffixes, both goals, trivia, UTF-8, exhaustion, token counts and trees |
| Early errors and diagnostic order | Open | Open | Open | Open |
| Resource limits and whole-file preservation | Open | Open | Open | Open |

## Filename API

Use [`seedbed_typescript::full::javascript`](../crates/seedbed_typescript/src/parser/full/javascript.rs).
`of_name` takes the entire path as bytes. Invalid UTF-8 or an unknown extension
returns `None`. Pass the host's default `SourceType` to `kind.source_type`.
`kind.scanner_mode()` selects the shared scanner's JSX capability. It does
not select a JavaScript grammar by itself.

## Proof boundary

[FileKind.lean](../lean/Spec/TypeScript/JavaScript/FileKind.lean) proves
`FileKind.disjoint` for every Lean string. If the JavaScript classifier accepts
the path, the existing TypeScript classifier returns `none`. The two classifiers
use the same path normalization and basename. The final three characters of every
JavaScript suffix include `j`. No TypeScript suffix has this property.

The [translation proofs](../lean/Proofs/TypeScript/JavaScript/FileKind.lean)
cover every byte slice for `of_name`. The theorem `of_bytes_text` connects it to
the string specification. For every UTF-8 path, `javascript_disjoint_spec`
proves that the two translated Rust classifiers cannot both accept it.

## Angle brackets

[Grammar.lean](../lean/Spec/TypeScript/JavaScript/Grammar.lean) specializes the
shared grammar. Language and scanner mode are independent. JavaScript declines
`type_arguments_in_expression`, `type_arguments`, `type_parameters` and
`type_assertion` before scanning. This includes the speculative expression
probe, its diagnostic retry and direct type arguments on a JSX tag. A zero
depth still gives exhaustion. A missing rule still reports pending work.
`grammar_checked` reuses the full grammar's ranks and progress certificate.
`typescript_run` and `typescript_file` preserve every TS and TSX specification
result at every depth, including failures and committed traces.

In [AngleExamples.lean](../lean/Spec/TypeScript/JavaScript/AngleExamples.lean),
`javascript_comparisons` groups `f<T>(x)` as `(f < T) > (x)` under both
scanner modes. The inner comparison ends at byte 3 and the outer one at 7.
`typescript_call` keeps the generic call and scans the opening angle with
the type delimiter goal. The examples also cover shifts, optional calls,
assertions, generic arrows and JSX opening tags.

The [incremental reader](../lean/Spec/TypeScript/Full/ReadRun.lean) keeps the
language on its input across recursive calls, including entry into JSDoc.
[Driver.lean](../lean/Spec/TypeScript/JavaScript/Driver.lean) proves that the
complete incremental rule set agrees with the specialized grammar for every
source and depth. The equality covers every rule, starting context and byte.
`driver_typescript` recovers the original evaluator on TS and TSX.
`driver_comparisons` checks the same tree and tokens through the reader.

The low-level Rust entry `javascript::probe_incremental` takes the bytes,
a `full::Parser` initialized with the scanner mode, a `Request`, a `Rule` and
the selected `SourceType`. The request supplies the starting context, byte
and depth. A probe preserves the caller's `await_context` even in a module,
since a nested function may disable it. A successful probe may leave a
suffix. `javascript::parse_source_file` initializes the top-level await
context from the effective source type and requires EOF.

[The driver proof](../lean/Proofs/TypeScript/JavaScript/Driver.lean) connects
the translated probe to the specialized grammar for every exposed rule. It
retains the shared arena and trace relation and excludes pending rules.
The concrete expression theorems use byte zero, root context and depth 96.
They give the two different views of `f<T>(x)` or require evidence that the
arena or log reached its capacity. Each probe starts with a fresh failure
cache. `Memory.Sound` ties all entries to the same bytes and language through
stack pushes and pops. The original TS and TSX entry still has its full
`probe_complete_spec` statement.

The [arrow choices](../lean/Spec/TypeScript/Full/ArrowChoices.lean) omit
`generic` and `async_generic` in JavaScript before any lookahead can commit
to a typed head. The [driver proof](../lean/Proofs/TypeScript/Parser/DriverArrowDelimited.lean)
covers this choice for both ordinary and async arrows. In JSX, `<T,>(x)=>x`
fails on the comma at byte 2. TSX still accepts the generic arrow.

The [async arrow grammar](https://tc39.es/ecma262/2026/multipage/ecmascript-language-functions-and-classes.html#sec-async-arrow-function-definitions)
leaves `async` as a name in `[async < x, y]`. The array has two elements.
The [JSX attribute grammar](https://github.com/react/jsx/blob/main/spec.emu)
allows `<A extends B/>` with two attributes. TypeScript 5.9.3 and 6.0.3
both report TS1005 at bytes 13 and 12 respectively for these examples
in JS and JSX modes. Seedbed accepts the array in JS and JSX, accepts
the tag in JSX and preserves both TSX parser errors.

## Required type operands

The JavaScript grammar declines the shared `type` rule. After an annotation
colon, the enclosing rule requires a type, so the miss becomes a parse error
at the byte after the colon. The same mechanism rejects the type operand of
`as` and `satisfies`. A speculative arrow can still roll back. In
`a ? b ? (x) : y => z : c` the arrow begins at byte 14 on the false side
of the inner conditional. The tests also keep labels, object keys and
binding renames distinct from annotations.

The [Lean examples](../lean/Spec/TypeScript/JavaScript/AnnotationExamples.lean)
and [Rust proofs](../lean/Proofs/TypeScript/JavaScript/Annotation.lean) cover
the file rule on `const 𐐀: T = 1` for both JavaScript goals and scanner modes
at depth 128. It reports byte 11 or a capacity failure. The TypeScript file
rule accepts the 17 bytes. Both compiler versions in JS mode recover a tree
and issue TS8010 later on the type at bytes 12–13. The compiler's diagnostic
phase and range differ from the grammar's required-operand failure.
Optional parameter markers and import-equals declarations still need
their own checks. Type-only ES module clauses are checked on the raw tree.

## Raw file

[File.lean](../lean/Spec/TypeScript/JavaScript/File.lean) validates all bytes,
sets the initial await context from the selected source type and runs the
shared file rule once. The statement list ends before trailing trivia.
The EOF token owns that trivia. A different token reports its own starting
byte. The source root has no TypeScript declaration or reparse metadata.
For every success, `parse_replay` proves that replaying the recorded lexical
goals gives exactly the committed tokens and rebuilding them gives the
original bytes. At any depth, the result is either exhaustion or the same
as at full fuel. At full fuel only a hit or a lexical or syntax error remains.

The [examples](../lean/Spec/TypeScript/JavaScript/FileExamples.lean) distinguish
division from a regular expression in `await /x/g` and two statements from
one across the newline in `await\nx`. A later export cannot change a Script
to a Module. The raw tree can represent a forbidden static export in Script
or a forbidden identifier in a nested function. The source-type restrictions
and other early errors remain open.

The [Rust entry](../crates/seedbed_typescript/src/parser/full/javascript/source.rs)
takes the bytes, a JavaScript file kind, the default source type and a depth.
Use `full::sufficient_depth(src.len())` when available. It returns `None` if
the bound does not fit. On success, inspect `file.source_type()` for the
effective goal and `file.statements().values` for the top-level node IDs.
Follow them with `file.node(id)`. The arena can also contain discarded parses.
`file.trace()` exposes only the live token prefix through EOF.

The [translation proof](../lean/Proofs/TypeScript/JavaScript/File.lean)
relates the decoded arena and all public accessors to the same full-fuel
file and derivation. A lexical or syntax error has the specification's
byte offset. A raw miss or pending rule cannot reach the caller. The depth
bound excludes exhaustion. A capacity error requires a matching execution
of the file probe with a full arena or token log.

The file owns the same statement list, arena, EOF and trace that the
shared tree walk borrows. Its private storage uses the scanner mode for
the node layout and has no declaration, hint or reparse flags. The
JavaScript source type remains explicit. A check that needs strictness
or module context must use that source type. `SourceFile.Valid.root`
proves that the walk starts at the JavaScript source root.

The [coverage check](../tools/typescript/coverage.py) registers JavaScript
parser entries separately. It requires the exact Rust path and the generated
ledger row naming the proof, module and witness. A JavaScript entry cannot
discharge either `source_file` alternative in the TypeScript inventory.

## Type-only module syntax

[ModuleSyntax.lean](../lean/Spec/TypeScript/JavaScript/ModuleSyntax.lean)
checks the completed tree. An import or export marked type-only reports
the whole declaration. A type-only specifier reports its own range,
including any alias. The check reads flags set by the shared grammar.
For example, `import type from 'm'` binds a value named `type`, whereas
`import type from from 'm'` imports the type named `from`.

The eight alternatives occupy priorities 352 through 359. Shared check
keys keep their indices. The list reserves those indices without enabling
the corresponding TypeScript checks in JavaScript. The cursor returns
the same minimum as the list of reachable violations, ordered by byte
start and then priority. Parse failures take precedence over all later
issues. A clean result preserves the original tree, stop and trace.

The [examples](../lean/Spec/TypeScript/JavaScript/ModuleExamples.lean)
include both spellings of `type as`, a multibyte alias range, a later
parse error and successful checked TypeScript files. Import-equals
declarations, module placement and the remaining restrictions are open.

Call [`javascript::module_syntax::run`](../crates/seedbed_typescript/src/parser/full/javascript/module_syntax.rs)
on a parsed JavaScript file with a limit on the number of enclosing
nodes. `Ok(None)` means this group found no violation. `Ok(Some(issue))`
contains the priority and byte range. `Err(Limit::Capacity)` means a
reachable path exceeded the limit, even if a shallower declaration
already failed. The [proof](../lean/Proofs/TypeScript/JavaScript/ModuleSyntax.lean)
relates the translated visitor to the minimum over the whole source tree.

For one call use [`javascript::checked::read`](../crates/seedbed_typescript/src/parser/full/javascript/checked.rs)
with source bytes, kind, default source type, parser depth and walk limit.
This first checked entry runs only the type-only ES module restrictions.
Its [proof](../lean/Proofs/TypeScript/JavaScript/Checked.lean) preserves
the raw parser failures and the successful tree and trace. In particular,
for `import type X from 'm'` in a JavaScript module at depth 128 and
walk limit 3, the translated entry reports priority 352 over bytes
0 through 22 exclusive. The only other outcome requires evidence of
arena or token capacity exhaustion. A walk limit of 2 fails in Rust.

## External evidence still needed

Track test262 outcomes by goal, compiler comparisons by version and phase,
project results by corpus revision and benchmarks by host and build profile.
No JavaScript corpus, compiler parity or performance result is claimed yet.
