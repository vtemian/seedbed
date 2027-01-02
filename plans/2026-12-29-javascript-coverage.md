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
| Private names in optional chains | `grammar_optional_suffix`, `grammar_optional_chain`, `property_hit` | `driver::optional::name` | `Plan.name_spec`, `javascript_probe_spec` | Lean and Rust check tree shape, tokens, TS/TSX errors, reads, calls and deletion. Eight test262 variants corrected |
| Incremental reader | `Full.Read.run`, `driver_run` | `javascript::probe_incremental` | `javascript_probe_spec` | Both scanner modes and source types, lookahead errors, depth before miss |
| Required type operands | `typed_miss`, `binding_error` | Type entry guard | `javascript_typed_miss_spec`, `javascript_binding_error_spec` | Annotations, assertions, alias, conditional arrows and UTF-8 offsets |
| Type-only ES module imports and exports | `ModuleSyntax.read`, `clean`, `minimum`, `cursor` | `module_syntax::run` | `javascript_module_run_spec` | Lean and Rust for eight forms, ordinary names, UTF-8 ranges and competing errors. Lean for TS/TSX and Rust for capacity |
| Checked file with type-only module restrictions | `finishChecked`, `import_result` | `checked::read` | `javascript_read_spec`, `javascript_import_type_spec` | Parse precedence, preserved trace, type-only import at the traversal bound, TS and TSX acceptance |
| Other TypeScript exclusions | Open | Open | Open | Open |
| Lexical goals and Annex B | Open | Open | Open | Open |
| Expressions, patterns and JSX | Open | Open | Open | Open |
| Statements, functions and classes | Open | Open | Open | Open |
| Raw file, await context and EOF | `parseFile`, `parse_replay`, `fuel_enough`, `parse_outcome` | `javascript::parse_source_file` | `javascript_parse_source_file_spec`, `javascript_file_view_spec`, `javascript_sufficient_depth_spec` | Lean and Rust for all suffixes, both goals, trivia, UTF-8, exhaustion, token counts and trees |
| Jump targets, labels, switch, throw and return | `Checks.flow_exact`, `label_reset`, `clean`, `minimum`, `cursor` | `checked::read` | `javascript_read_spec`, `duplicate_in_scope_spec` | Twenty-five Lean examples, Rust tests with all four suffixes, test262 |
| Strict directives and parameter lists | `Checks.strictParameter`, `directive_key` | `directives::strict_parameter` in `checked::read` | `strict_parameter_spec`, `javascript_read_spec` | Seventeen Lean examples, all four suffixes and TS/TSX preservation in Rust, test262 |
| Strict bindings, direct writes and `with` | `Checks.strict_exact`, `Full.Visit.strict` | `checked::strict_names` | `check_strict_names_in_spec`, `javascript_read_spec` | Both source types, all four suffixes, TS/TSX and test262 |
| Identifier and private field deletion | `Checks.delete_grouping`, `Full.OperatorCheck.deletePrivate` | `strict_names::strict_delete`, `operator::deletion` | `strict_delete_spec`, `deletion_spec`, `javascript_read_spec` | Lean and Rust for grouping, UTF-8, JSX, final and intermediate accesses, test262 |
| Private identifier placement | `Checks.private_exact` | `checked::private_names` | `private_names_spec`, `javascript_read_spec` | Eighteen Lean examples, Rust tests for all four suffixes, TS and TSX preservation, test262 |
| Private name visibility | `PrivateScope.valid_iff`, `declared_iff`, `clean` | `class_private::scope::violation` | `violation_spec`, `javascript_read_spec` | Lean and Rust for forward references, nested classes, JSX, escapes and invalid positions, TS/TSX preservation, test262 |
| Other early errors | Open | Open | Open | Open |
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
The checked entry combines the type-only ES module restrictions with
the directive, strict mode, private name and control flow checks below.
Its [proof](../lean/Proofs/TypeScript/JavaScript/Checked.lean) preserves
the raw parser failures and the successful tree and trace. In particular,
for `import type X from 'm'` in a JavaScript module at depth 128 and
walk limit 3, the translated entry reports priority 352 over bytes
0 through 22 exclusive. The only other outcome requires evidence of
arena or token capacity exhaustion. A walk limit of 2 fails in Rust.

## Strict directives

A [Use Strict Directive](https://tc39.es/ecma262/2026/#sec-directive-prologues-and-the-use-strict-directive)
in a function body requires a simple parameter list. Priority 0 marks
the first parameter with a default, a rest marker or a binding pattern.
An enclosing directive or the implicit strictness of class code alone
does not impose this restriction. A concise arrow returning a string
has no directive prologue.

The [JavaScript check](../lean/Spec/TypeScript/JavaScript/Checks.lean)
compares the literal bytes including the quotes. For example,
`function f(x=0){'use \x73trict'}` is valid JavaScript.
The [shared proof](../lean/Proofs/TypeScript/Check/FullDirectives.lean)
covers both the raw spelling for JavaScript and the existing decoded
comparison for TypeScript. The latter still reports the parameter at
bytes 11–14 in TS and TSX. The [examples](../lean/Spec/TypeScript/JavaScript/DirectiveExamples.lean)
cover escaped text followed by a real directive, a line continuation,
an empty statement, methods, setters, generators and arrows.

## Strict names and statements

[Module and class code](https://tc39.es/ecma262/2026/#sec-strict-mode-code)
is strict. A Script or function body can enter strict mode through
its own directive prologue. A directive in an ordinary block has no
such effect. The [visitor](../crates/seedbed_typescript/src/parser/full/javascript/checked.rs)
uses the effective source type even in a file without imports or exports.
The [shared checker proof](../lean/Proofs/TypeScript/Check/FullStrictNames.lean)
accepts either setting. Its TypeScript entry still derives the setting
from the file's module indicator.

| Priority | Checked in strict code |
|---:|---|
| 4 | `eval` and `arguments` in variable, parameter, binding element and function names, direct assignments and updates |
| 5 | The `with` keyword of a `with` statement |
| 6 | The identifier in `delete x` or `delete ((x))` |

The [examples](../lean/Spec/TypeScript/JavaScript/StrictExamples.lean)
distinguish a binding from a property key and an identifier from a
property access. JavaScript permits `delete 0` and non-strict
`delete x`. The latter reports priority 34 in a TS or TSX script.
With a trailing `export {}`, the same operand instead reports priority
6 in TypeScript. Both ranges cover the identifier.

The [delete operator](https://tc39.es/ecma262/2026/#sec-delete-operator)
looks through parentheses. `delete_grouping` proves that one more pair
does not change the identifier check. The first enclosing expression
other than parentheses determines the operand. For example, a comma
expression in `delete (x, y)` allows both names. Priority 35 marks
the final private access in `delete (this.#x)`, excluding parentheses.
Deleting a public property of the value in `this.#x.a` is allowed.

Open cases include strictness of function names and parameters from
the function's own directive, class and import bindings, grouped writes,
destructuring assignments, loop targets and contextual reserved words.

## Private names in optional chains

The [optional chain grammar](https://tc39.es/ecma262/2026/#sec-optional-chains)
permits a private name immediately after `?.` and later in the chain.
[Chain.lean](../lean/Spec/TypeScript/JavaScript/Chain.lean) specializes
only the outer property validation. The two form equalities retain the
property token test, cut and all other alternatives. Given a successful
property read, `property_hit` preserves its node, stop byte and trace.
The [driver](../crates/seedbed_typescript/src/parser/driver/optional.rs)
applies the private-name restriction in TS and TSX. Both report the
byte immediately after the dot, even when trivia precedes the name.
An invalid token such as `+` in `obj?.  +` is reported at its own start.
The [proof](../lean/Proofs/TypeScript/Parser/DriverOptionalName.lean)
relates the scanned token kind to the parsed node and uses the language
on the reader input to choose the result.

The [examples](../lean/Spec/TypeScript/JavaScript/OptionalExamples.lean)
check the two property nodes, token spans and grammar marks in
`o?.#x.#y`. Inside a class, `delete this?.#x` now reaches priority 35
while `delete this?.#x.a` is allowed.

## Private identifier placement

The [checked entry](../lean/Spec/TypeScript/JavaScript/Checks.lean) applies
four shared checks after parsing. The raw entry can return the tree for
`o?.#x` outside a class. The checked entry marks `#x` at bytes 3–5.

| Priority | Condition |
|---:|---|
| 39 | A private identifier decodes to `#constructor` |
| 40 | A private access or bare private identifier appears outside a class |
| 41 | A misplaced private identifier in a class, such as `o[#x]` or `(#x) in o` |
| 63 | A private identifier names an object literal member |

The [examples](../lean/Spec/TypeScript/JavaScript/PrivateExamples.lean)
distinguish an object literal key from a computed key containing `#x in o`.
In `({#constructor:1})` the two candidate ranges start at the same byte,
so priority 39 wins over 63. In `o.#x;class C{#constructor;}` the earlier
access wins at priority 40.

## Private name visibility

[PrivateScope.lean](../lean/Spec/TypeScript/JavaScript/PrivateScope.lean)
specifies [private name visibility](https://tc39.es/ecma262/2026/#sec-static-semantics-allprivateidentifiersvalid)
on the raw file tree. Each enclosing class body contributes the decoded names
of all its private fields, methods and accessors, including later members.
Entering a nested function preserves those names. A class's `extends`
expression can see names from an outer class. Its own body contributes
names only on paths through the class's member list.

`declared_iff` relates the search over ancestors and members to membership
in the combined list of names. `valid_iff` distinguishes a declaration from
a reference requiring a matching name. The [examples](../lean/Spec/TypeScript/JavaScript/ScopeExamples.lean)
reject a direct `super.#x` access and a bare private identifier in `for…in`.
They accept `super.x.#x` when `#x` is in scope.

`bucket_exact` proves that selecting a bucket by decoded name and testing
equality there gives the same answer as checking every member. This holds
for every function from names to bucket indices, including a constant
function. The examples distinguish `#Aa` and `#BB`, preserve escaped spellings
and check that sibling classes at the same depth have separate scopes.

The [Rust lookup](../crates/seedbed_typescript/src/check/class_private/scope.rs)
walks the enclosing path and searches each class body until it finds a
match. It compares decoded names without allocating a name table. The
[proof](../lean/Proofs/TypeScript/JavaScript/PrivateScope.lean) connects
both loops to the specification. Priority 360 marks a private identifier
with no valid declaration or reference. At the same byte, a more specific
placement check still wins. The shared TS and TSX checked entries continue
to accept `class C{m(){return this.#x}}`. Duplicate declarations remain open.

## Control flow and diagnostic order

The [Lean checked entry](../lean/Spec/TypeScript/JavaScript/Checks.lean)
uses the explicit Script or Module goal, even when there are no imports.
It includes ten control flow checks from
[ECMA-262 clause 14](https://tc39.es/ecma262/2026/multipage/ecmascript-language-statements-and-declarations.html).
The shared checks keep their original priorities.

| Priority | Condition |
|---:|---|
| 8–10 | Unbound break, unbound continue or jump across a function or static block |
| 11 | Duplicate label in the current label scope |
| 12–13 | Missing break target or invalid continue target |
| 14 | Second default clause |
| 15 | Line terminator after throw |
| 16–17 | Return outside a function or in a static block |

These are checks on a raw parse. A parse error wins even if a check
would have reported an earlier byte. The cursor visits nodes in preorder.
`minimum` proves that the winning issue occurs at a reachable node, has
the least start and priority, and precedes any other equal candidate.
The [examples](../lean/Spec/TypeScript/JavaScript/FlowExamples.lean) include
competing module and flow issues and a zero-width range after a multibyte
prefix. A [setter](https://tc39.es/ecma262/2026/#sec-method-definitions)
may return a value in JavaScript, so priority 18 stays specific to
TypeScript. For priority 11 the [shared label search](../lean/Proofs/TypeScript/Check/FullJumpDuplicate.lean)
compares decoded names up to the nearest function. In JavaScript,
[static blocks](https://tc39.es/ecma262/2026/#sec-class-definitions-static-semantics-early-errors)
also start a fresh label scope. The original `duplicate_spec` still holds
for TypeScript. Tests cover both answers for `a:{class C{static{a:;}}}`.

The [translated visitor proof](../lean/Proofs/TypeScript/JavaScript/Checked.lean)
uses the TypeScript proofs for switch, throw, jumps and returns. Each visit
compares the shared results, directive and module issues before
updating the best result for the whole file. A skipped TypeScript check
cannot displace a JavaScript diagnostic. The separate `module_syntax::run`
API still checks only the module group.

## Project probes at the file-entry milestone

The [batch driver](../crates/seedbed_typescript/examples/ts_scan/javascript.rs)
uses `ts_scan js-corpus`. Each request consists of a UTF-8 header
`path<TAB>script|module<TAB>byte-count<LF>` followed by exactly that many
source bytes. The next header follows immediately. Success reports the EOF
byte and token count including EOF. Rejections distinguish lexical names,
syntax offsets and later issues with priority and range. A resource limit,
miss or pending rule cannot count as a syntax error.

The first release-driver probe used the parser from
[e0dd83c7](https://github.com/vtemian/seedbed/commit/e0dd83c74b038414e923aff71e333448319d7a92).
It read every file with the listed suffix below each root without executing
the sources. RxJS 7.8.2 came from the npm archive with SHA-256
`2312f8ffd9726ffd7bd53ea12c5f13663d09a3dc3326f448c70b88f5ef6fac82`.
The Preact 10.27.2 checkout was
[0dbe6367](https://github.com/preactjs/preact/tree/0dbe6367842c055637ba67814b37f488a9ad7211).

| Root | Suffix | Goal | Files | Bytes | Accepted |
|---|---|---|---:|---:|---:|
| RxJS dist/esm | .js | Module | 251 | 243,579 | 251 |
| RxJS dist/cjs | .js | Script | 250 | 411,546 | 250 |
| Preact | .js | Module | 165 | 1,056,490 | 73 |
| Preact | .jsx | Module | 34 | 43,397 | 34 |

On Node 26.13.1, TypeScript 5.9.3 and 6.0.3 reported zero parse diagnostics
for all 700 files. Their `getChildren` traversals agreed on symbolic kinds,
ordering and UTF-16 positions with JSDoc parsing disabled. Both versions
allow JSX in JS mode. The 92 Preact JS files that Seedbed rejected all
contained JSX and passed in Seedbed's JSX mode. In 73 files the syntax
offset matched a JSX root's UTF-8 start. The other 19 offsets need review.
These probes cover acceptance and compiler version differences. Exact
Rust and Lean trees, committed tokens and later diagnostics remain separate work.

## Shared TypeScript performance

On Spark Linux ARM64, rustc 1.96.0 release builds of `ts_corpus` for base
`c799fe74` and PR 181 candidate `d9c75d3b` accepted the same 291 TS and TSX
files from RxJS src and Preact, including 19 TSX files, totaling 1,133,818
bytes. The single-threaded driver loaded and checked files before timing.
Each build ran seven repetitions in each order under the exclusive queue
lock with no CPU pinning. One-minute host load ranged from 19 to 22 on
20 cores. Parse and whole-file timings include destruction.

| Stage | Base median (range), ms | Candidate median (range), ms |
|---|---:|---:|
| Parse | 98.71 (98.43–99.34) | 99.93 (98.88–100.65) |
| Checks | 78.23 (77.44–85.73) | 77.34 (76.63–81.06) |
| Parse and check | 177.57 (176.58–182.33) | 177.03 (176.17–178.10) |

Peak process RSS reached 14,052 KiB and 14,064 KiB respectively.
Parsing took longer in both orders. The shared reader carries an additional
language field and several probes branch on it. The timing does not isolate
the cost of either change. JavaScript timings remain open.

## test262 input inventory

The [case reader](../tools/typescript/javascript/test262_cases.mjs)
uses the [suite's interpretation rules](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/INTERPRETING.md).
Only metadata goes through YAML. The parser input preserves the original
bytes, including the metadata block, byte order mark and line endings.
The strict variant adds `"use strict";` followed by LF at byte zero.
Module and raw files receive no prefix. Tests with `onlyStrict` receive
only the prefix variant. Those with `noStrict` keep only the original.

At [3bdf15a6](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7),
54,111 tracked JavaScript tests under `test/` yield 52,581 original
Scripts, 50,542 prefixed Scripts and 847 Modules. The 295 files ending
in `_FIXTURE.js` are dependencies. Of the 103,970 test variants, 8,965
require rejection during parsing or early error checking. Expected
resolution and runtime errors still require acceptance by the parser.

The suite's `features.txt` identifies proposals. Separate the 5,060
proposal variants and the 957 additional variants tagged
`explicit-resource-management` from the 97,953 remaining variants.
The suite lists resource management as standard. Its declaration syntax
appears in the [2027 draft](https://tc39.es/ecma262/multipage/ecmascript-language-statements-and-declarations.html)
and is absent from the [2026 grammar](https://tc39.es/ecma262/2026/multipage/ecmascript-language-statements-and-declarations.html).
No unknown feature tags occurred.

## Parsing test262

After `make ts-tools`, run `make js-test262 TEST262=/path/to/test262`.
Add `JS_REPORT=/path/to/new.jsonl` for one row per variant. The report
includes the path, flags, feature tags, expected phase and type, actual
stage, input length and outcome. Offsets in `result` index the parser
input. The optional `range` refers to the original bytes before inserting
a directive. A point error uses the same byte for both endpoints.

The [runner](../tools/typescript/javascript/test262.mjs) measures agreement
on acceptance. It reports differences and fails on unknown groups,
malformed responses and unresolved cases. Lexical errors, syntax errors
and later source checks can all satisfy a parse negative. A match does
not establish that the refusal had the intended cause. The driver has a
2 GiB address-space limit and a 90 second timeout per batch. A signal
or timeout splits the batch down to individual cases with a 20 second
timeout. No test source, fixture or harness code runs.

The first Spark run used the release driver from `e1b67fab` and the
test262 revision above. It produced 103,970 distinct path and variant
pairs, without resource failures.

| Group | Expected acceptance observed | Expected rejection observed | Unexpected acceptance | Unexpected rejection |
|---|---:|---:|---:|---:|
| Standard | 89,442 | 2,260 | 6,114 | 137 |
| Proposal | 4,596 | 174 | 290 | 0 |
| Later resource declarations | 830 | 14 | 113 | 0 |

Of the 137 standard cases rejected unexpectedly, 40 failed lexically
and 97 failed in the parser. The two class directories account for 72
of these and 2,168 unexpected acceptances. Open cases include class
fields named `get` before a line break, assignment targets,
regular expressions, Unicode 16 and 17
identifier characters and HTML comments in Scripts.

After enabling the first nine control flow checks, 93 standard variants changed
from unexpected acceptance to expected rejection. All other results matched
the first report exactly. All nine priorities occurred among these cases.
The duplicate label check corrected three more standard variants and
left every other result unchanged. Checking raw strict directives on
non-simple parameter lists corrected 220 further variants at priority 0.
No other variant changed.

The strict mode checks corrected 133 more standard variants. Of these,
122 were restricted names, ten were `with` statements and one was
identifier deletion. No other variant changed.

The deletion checks corrected another 385 standard variants. Of these,
384 now report a private access at priority 35 and one reports a grouped
identifier at priority 6. Every other variant kept its previous result.

Private names in optional chains corrected eight standard variants that
previously failed to parse. Every other result stayed the same.

Private identifier placement corrected 105 standard variants. Of these,
24 report priority 39, 51 report 40, six report 41 and 24 report 63.
Every other result stayed the same.

The scope check corrected 156 more standard variants at priority 360.
Every other result stayed the same. The standard group now has 89,450
expected acceptances, 3,355 expected rejections, 5,019 unexpected
acceptances and 129 unexpected rejections.
