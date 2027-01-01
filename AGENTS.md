# seedbed

A single Rust binary that checks code rules and guardrails as fast as possible. Python is supported.
TypeScript and TSX are in development.

The foundation is our own Python tokenizer and parser, written in Rust and formally verified in
Lean. Everything else is built on top of it. We do not depend on ruff, tree-sitter or any other
parser.

## How verification works

`Rust → Charon → LLBC → Aeneas → Lean`. Charon extracts the crate from the Rust compiler, Aeneas
turns it into pure Lean functions, and we prove theorems about those functions. The proofs are about
the translated code, so the Rust in a verified crate must stay inside what Charon and Aeneas accept.

The generated Lean under `lean/SeedbedPython/` and `lean/SeedbedTypeScript/` is committed. Never edit
it by hand: change the Rust and run `make translate`. `make verify` fails when a fresh translation
changes a committed file, adds a file git does not track, or no longer produces a committed
file. Hand-written Lean lives in two places: the specification of the grammar in `lean/Spec/` (a
PEG semantics, the grammar, the tree actions, examples checked against CPython's trees), with the
lexical rules under `lean/Spec/Lexical/` (see Lexical specification), and the proofs in
`lean/Proofs/`, with the parser's under `lean/Proofs/Parser/`.

A crate is verified when its `Cargo.toml` has:

```toml
[package.metadata.seedbed]
verified = true
```

`crates/seedbed_python` and `crates/seedbed_typescript` use this workflow.

## Commands

```sh
make check    # every check below; run it before you say a task is done
make fmt      # fix formatting
make tools    # download the pinned Aeneas release (Aeneas, Charon, Lean library) into .tools/aeneas
make ts-tools   # install the TypeScript compiler used by the comparison tools
make ts-oracle  # exercise the compiler's parser and later diagnostic stages
make ts-grammar # check specification imports, compiler sources, inventory and pending alternatives
make ts-generate # regenerate TypeScript grammar lists, token kinds and Unicode tables from Lean
make ts-line     # compare line endings across Lean, Rust and TypeScript
make ts-utf8     # compare raw byte reads and suffix validation against strict UTF-8 decoding
make ts-unicode  # compare identifier starts and continuations over all Unicode code points
make ts-words    # compare names and keywords across Lean, Rust and TypeScript
make ts-numbers  # compare numeric literals and BigInt suffixes in Lean, Rust and TypeScript
make ts-strings  # compare string spans, flags, UTF-16 values and errors in Lean, Rust and TypeScript
make ts-punct    # compare punctuation spellings, adjacent pairs and contextual splits
make ts-regex    # compare regular expression boundaries, classes, escapes and flags
make ts-templates # compare template fragments, escape errors, raw spans and cooked values
make ts-jsx       # compare JSX child delimiters, text, whitespace flags and raw attributes
make ts-goals     # compare token boundaries under every lexical goal in TS and TSX
make ts-scan-probes # compare scanner goals, trivia and errors in Lean, Rust and TypeScript
make ts-scan      # compare scanner fixtures at the requested byte and lexical goal
make ts-file-kinds # check suffixes, declaration files, angle restrictions and module reparse decisions
make ts-tree-probes # exercise tree projection and committed token traces
make ts-ast       # compare trees and parse errors across Rust, Lean and TypeScript
make ts-checks    # compare checked files, near misses and diagnostic suppression
make ts-limits    # compare valid files at and just beyond the Rust depth limit
make ts-corpus TS_CORPUS=<folder>  # compare acceptance and first checks with TypeScript (not part of make check)
make ts-bench TS_CORPUS=<folder>   # time the full parser and checks beside createSourceFile (not part of make check)
make translate  # Rust to LLBC with Charon, LLBC to Lean with Aeneas for both languages
make translate-ts  # regenerate lean/SeedbedTypeScript only
make verify-ts     # check the translation, specification and proofs for TypeScript
make generate   # rewrite lexer/xid.rs, check/unicode.rs, tree.rs, examples/tree/fields.rs, seedbed_python_ast/src/children.rs and node_type.rs,
                # lean/Spec/Grammar.lean (tools/gen_lean_grammar.py)
make ast        # compare seedbed's trees with python3.14's ast.parse on the fixtures
make ast ONLY=<group>/<rule>  # only that group, that rule's <rule>__<n>.py files, or the one file <rule>__<n>
make corpus-tokens  # compare tokens with tokenize on the python3.14 standard library (not part of make check)
make corpus-ast     # compare trees with ast.parse on the python3.14 standard library (not part of make check)
make release    # native profile-guided release of the library and executables
make bench      # time that release and ast.parse over the same accepted python3.14 standard library files
make bench-baseline  # same benchmark with Cargo's ordinary release profile
make bench-compare BASELINE=/path/to/bench  # compare with a saved release on this host
make rules         # rule fixtures, the inventory against the registered rules, and ruff's codes against ruff
make rules ONLY=<code>  # the rule tests, and that ruff code against ruff
make rules-corpus  # rules against their references on sisif, kos, helmut and the python3.14 standard library
                   # (not part of make check: it needs the checkouts named in tools/rules/corpus.tsv)
make rules-corpus ONLY=<rule>  # only that rule; SEEDBED_STDLIB=<folder> takes another standard library
make rules-graph   # import edges against import-linter's graph on kos and helmut (part of a full rules-corpus)
make rules-contracts # import-contracts against lint-imports on its fixtures and the three projects
make rules-tools   # install the pinned ruff, pylint, vulture and import-linter into .tools/rules-venv
make bench-rules   # time a release seedbed check on the three projects, best of 7 (not part of make check)
```

`make check` runs the pinned toolchain check, `make ts-oracle`, `cargo fmt --check`, clippy
with warnings denied, Rust tests and the release driver unit tests, `tools/check_core.py`,
`make grammar`, `make generated`, which runs
`make generate` and fails if `lexer/xid.rs`, `check/unicode.rs`, their Rattle tables, `tree.rs`, `examples/tree/fields.rs`,
`children.rs` or `node_type.rs` of `crates/seedbed_python_ast/src`, or `lean/Spec/Grammar.lean` then differs
from the file in the index or is not tracked, `make tokens`, which compares our tokens with CPython's `tokenize` on the files in
`crates/seedbed_python/resources/tokens/` and checks
that both seedbed and CPython (`tokenize` or `compile`) refuse every file in
`crates/seedbed_python/resources/tokens_reject/`, `make ast` (see Testing), `make rules` (tests of `seedbed_rules`, `tools/rules/check_rules.py` and `tools/rules/diff_ruff.py`), and `make verify`, which retranslates the
two crates, fails if the generated Lean changed, if the word `sorry`, `axiom`, `admit` or
`native_decide` appears in `lean/Proofs`, `lean/Spec` or either translation, or if `omega`,
`set_option` or a comment appears in `lean/Proofs` or `lean/Spec`, and builds the four Lean
libraries `SeedbedPython`, `SeedbedTypeScript`, `Spec` and `Proofs` with warnings as errors. The
pre-commit hook runs the same target (`git config core.hooksPath .githooks`).

`make grammar` checks that every rule of `crates/seedbed_python/grammar/python.gram` reachable from
`file` (without the `invalid_*` rules) has a `parse_<rule>` function and a `parse_<rule>_spec`
theorem, or is listed in `pending_functions.txt` or `pending_proofs.txt` in the same folder (both are empty now). A rule
must leave a list when it is done, and `theorems.txt` names the top-level theorems that must stay.
Use CPython 3.14.10 as `python3.14` for fixture comparisons. Both CI jobs that
compare trees read `tools/python-oracle-version`. Review the grammar, proofs and fixtures together when
updating the oracle. The benchmark and release packaging jobs only use
Python as a build tool or corpus source and can follow the 3.14 series.

If the system Python differs, install a local copy with
`uv python install "$(cat tools/python-oracle-version)" --no-bin --install-dir .tools/python`.
Make prefers that version when present and otherwise runs `python3.14` from `PATH`.

The Makefile puts rustup's cargo first on `PATH`: only rustup honours `rust-toolchain.toml`.

## TypeScript and TSX

Follow [the TypeScript plan](plans/2026-12-19-full-typescript-grammar.md). Lean defines the
language. The [TypeScript v6.0.3 compiler](https://github.com/microsoft/TypeScript/tree/v6.0.3)
is a test oracle. Use Node 26.13.1 and run `make ts-tools` before the first `make check` and
after a lockfile change. The runtime pin and package version live in
`tools/typescript/package.json`. The lockfile pins the package integrity.

`make check` includes `ts-line`, `ts-utf8`, `ts-unicode`, `ts-words`, `ts-numbers`, `ts-strings`,
`ts-punct`, `ts-regex`, `ts-templates`, `ts-jsx`, `ts-goals`, `ts-scan-probes`, `ts-scan`,
`ts-file-kinds`, `ts-tree-probes`, `ts-ast`, `ts-checks` and `ts-limits`.
Select a group, rule or numbered case with `make ts-scan ONLY=jsx`,
`make ts-ast ONLY=arrow/arrow_function` or `make ts-ast ONLY=arrow/arrow_function__1`.
The last command runs both the accepting and rejecting TSX files.

Use the real file suffix under `crates/seedbed_typescript/resources/`. Track scanner requests
in `scan/cases.tsv` and every `ast/` and `reject/` fixture in `trees.tsv`. An accepted file must
match the compiler's tree and token boundaries through EOF. Its named alternative and byte
range must occur in Lean's committed derivation. That range starts before leading trivia.
Unfiltered `make ts-ast` requires all 65 initial pairs of alternative and dialect across the
accepting files. A rejection must match the recorded Lean error and byte offset and
include the specified compiler parse diagnostic, even if the compiler returns a tree.
For lexical errors the fixture must pair the scanner's error name with its compiler
code and the first diagnostic of that code must start at the recorded byte. For TS1351
convert only its start. The compiler can measure an identifier in decoded UTF-16 units
and end inside the surrogate pair of the first character in `1𐐀\u{61}`.
Test later syntax restrictions separately on isolated inputs. Unresolved names and
type mismatches alone do not make a file syntactically invalid.

`make ts-checks ONLY=jsx/duplicate_jsx_attribute` compares the raw tree and checked
result with the cases in `checks/cases.tsv`. Each refusal records the UTF-8 byte range
of the first duplicate name. The Rust error points to the start of that range.
The unfiltered run also checks that compiler diagnostic suppression leaves our answer unchanged.

The unfiltered `make ts-checks` also runs `tools/typescript/probe_syntax.mjs` on
the full Lean grammar. Each check needs a failing example and a passing near miss
in every listed mode. Both must parse. Compare the later diagnostic code and the
exact UTF-8 byte range, including zero-length ranges. If a violation marks both
declarations, list both ranges in source order. The probe checks every range in
Lean and the compiler and checks which issue Lean selects first. Suppression examples are
separate. As Rust checks land, register each implementation and add matching
fixtures to `checks/cases.tsv`. The unfiltered Rust comparison requires a pair
per registered alternative and mode.

The full Rust parser runs all 352 checks. `Full.FlowCheck.active` lists the 309 that do
not depend on a regex diagnostic. The other 43 come from `check::regex::check_regex`. Use `make ts-checks ONLY=parameter` to
select the parameter fixtures. The other
full groups include `object`, `member`, `module`, `attribute`, `computed`, `form`, `field`, `strict`, `context`, `flow`, `receiver`, `accessor`, `constructor`, `method`, `generator`,
`enum`, `operator`, `tuple`, `index`, `angle`, `regex` and `jsx`. The initial and full parsers
each need a separate pair for duplicate JSX attributes. The full parser also
checks empty initializers, comma expressions and the two module angle restrictions.

With no filter, compare every full file against Lean's complete list of checks
and against the list registered in Rust. The two lists are now the same. For example, `enum_member_check.private_name` has priority 328.
Compare all candidates at each visit before choosing a winner. For
`type X={[k,]:T}` the trailing comma has the lower priority number, but the
untyped parameter wins because it starts earlier. The specification
runs every check once for each diagnostic of a regex literal. The 309 other checks
give the same answer each time, so Rust runs them once per node. `visit_split` in
`Check/RegexSplit.lean` proves that adding the first regex issue gives the same minimum.

`make ts-corpus` reads a folder of TypeScript files, splits test files at `@filename`
lines and compares Rust with the compiler. It lists files that only one side rejects,
grammar errors only the compiler reports, and checks the compiler does not report at
that range. `semantic` in `corpus.mjs` names the codes that need types, symbols, flow
analysis or compiler options. Each Rust batch runs with a memory cap and a timeout.
See [the handoff](plans/2026-12-24-claude-handoff.md) for the open differences.

`driver/memory.rs` remembers up to 65,536 failed arrow functions, methods, mapped types
and expression type arguments by rule, position and context. Without it nested
`a ? (b = c) : d` takes exponential time. An entry is stored or used only outside
JSDoc parameter types and when the remaining depth is at least the Lean fuel bound,
so every deeper attempt would fail in the same way. `Memory.Sound` in `DriverMemory.lean`
states this, and `Delivers` in `DriverLoop.lean` carries it through the driver.
A smaller depth gives the same answers without the table. Pass
`full::sufficient_depth(length)` as the depth to `parse_source_file` or `checked::read`.
It is twice the fuel bound, and `sufficient_depth_source` proves that no parse then runs
out of depth. Large driver frames are boxed. Aeneas erases the box in the Lean translation.
`tests/nesting.rs` holds shapes that used to explode.

`make ts-limits ONLY=jsx` tests both sides of the JSX nesting limit. Each row of
`limits/cases.tsv` names a pair of valid programs with N and N + 1 nested occurrences of
one grammar alternative. Selecting either file runs the pair. Both programs must match
the compiler's tree with full Lean fuel. At Rust's `MAX_DEPTH`, Lean and both Rust
entry points must accept the smaller program and report exhaustion on the larger one.
Keep resource failures out of `reject/`.

Write the independent specification in `lean/Spec/TypeScript/` first. Bridge the generated
Rust definitions to it in `lean/Proofs/TypeScript/`. The first operation, `read_byte`, returns
the byte and next offset or `None` at and beyond EOF. A zero byte is data.

`make grammar` checks the imports of every TypeScript specification module with Lean.
Keep them within the specification and the Lean toolchain. The Python theorem check excludes
TypeScript proofs. Record the required statement of each completed TypeScript operation in
`lean/Proofs/TypeScript/Coverage.lean`. Lake checks the witness against the translated function,
the defining module and the allowed assumptions.

The initial parser inventory tracks 37 alternatives across 21 rules. Lean defines 34 in
`Spec.TypeScript.Initial.grammar`, with Rust implementations and proofs for all 34.
Angle assertions, constrained type parameters and block arrow bodies are defined only in
the full specification. `Spec.TypeScript.Full.grammar` defines 623 alternatives.
These cover semicolons, literals, names, modifier keywords, decorators, keyword expressions, meta-properties,
primary expression atoms, ordinary and tagged templates, arrays, objects,
spreads, calls, constructors, property and element access, optional chains, dynamic imports,
computed property names, binding patterns, updates, non-null assertions, unary and binary expressions,
grouping, comma expressions, assignments, conditionals, yield, arrow functions, function declarations
and expressions, object methods and accessors, classes and their members, type atoms,
qualified references, nested type arguments, type parameter lists, prefix type operators, type queries,
template literal types, import types and their attribute lists,
array and indexed access types, named and unnamed tuples, JSDoc-style function types,
module namepaths, prefixes and suffixes,
intersections, unions, conditional types, `infer`, function and constructor types, type predicates,
return annotations, formal parameters, object types, mapped types, property, method, index,
accessor, call and construct signatures, type member terminators, aliases, interfaces, heritage clauses,
enums, namespaces, ambient modules, blocks and statement lists, variable and resource
declarations, branches, jumps, loops, switch clauses, exception handling, static imports,
exports, module attributes, import-equals declarations, export assignments,
angle assertions, `as`, `satisfies`, instantiation expressions, JSX tags, attributes, children
and fragments. Twenty-six alternatives have both initial and full bodies.
The [generated manifest](crates/seedbed_typescript/grammar/manifest.tsv)
tracks 1268 alternatives across 374 rules, including lexical and file operations
and 352 later syntax checks.
See the [specification coverage report](plans/2026-12-23-typescript-specification.md)
for counts by group, phase boundaries and the grammar certificates.
The operator inventory names both the operand and
the suffixes at each binary level. Keep each suffix pending until its
grammar consumes the operator and its right operand. The `assignment_operator`
rule tracks all sixteen assignment tokens separately.
An empty `pending_spec.txt` covers the current inventory, including file construction.
`Full.checkAlternatives_exact` and `Full.checkAlternatives_unique` account for each
inventoried syntax check exactly once. The Rust and proof lists track their own remaining work.

`Full.parseChecked` first calls `Full.parseFile`. It preserves a parse failure or
returns the same source file on success. A later error carries its rule, alternative,
byte range and check priority. `Full.syntaxChecks` fixes priority by list position.
The first issue has the smallest byte start, then the lowest priority number.
Equal keys retain preorder. `SourceFile.checkWith_minimum` proves that the result
comes from a reachable node and precedes or ties all other candidates.
`Node.visits_siblings` proves that the next sibling sees its own field name
and the original enclosing path after a subtree.

`Full.Visit.reduce` uses an explicit stack and a running minimum. Each step
consumes one node from the remaining preorder and pushes its children with
their enclosing roles. `Full.parseCheckedStack_eq` proves that this gives
the same result as collecting the candidates. `Full.parseChecked_outcome`
identifies the winning check, priority and visit in the final tree, including
the scope of any regex diagnostic. The tree consists of the root, the selected
statements after any await reparse, and EOF.

`make ts-checks` compares the two Lean algorithms on every full syntax case.
In `tools/typescript/cases_order.mjs`, nested JSX expressions put the first
source error inside a tag whose enclosing attributes fail earlier in preorder.
Keep the assertion on both orders and the clean TSX case with speculative
type argument lists, parenthesized expressions and a generic arrow.

The current full checks cover directive prologues, strict and contextual names,
control flow, active labels, loop heads, switch defaults, throw line breaks,
variable lists and bindings, private enum names, JSDoc type forms, JSX attributes
and comma expressions, and angle restrictions for module suffixes.
Use the raw string spelling to enable strictness in a function body. The
non-simple parameter check uses the decoded directive and reports both the
parameter and the directive. The parameter comes first in source order.
The JSX attribute check compares both parts of namespaced names, skips spread
attributes and stops at the first duplicate or empty initializer in each tag.

`Full.assignmentPath` follows a target through array and object patterns,
parentheses and non-null assertions. `Full.Node.referenceBase` also unwraps
type assertions and `satisfies` when testing a write target. A property access
on a grouped optional chain can be assigned. An access still on the same
optional chain cannot. `Full.nearestContainer` skips arrows for `new.target`
and keeps them for top-level await checks. A `super` property access can
cross an arrow. A `super()` call cannot.

The object checks compare names only in literals. In a pattern, two properties
can bind the same key to different targets. A getter and a setter may share a
name. Compare decoded identifiers and quoted names in UTF-16. Computed keys
include literal strings, templates without substitutions and signed numbers.
Resolving an identifier's type to a singleton key requires semantic information.

`Full.NumberKey.read` reuses the lexical number reader. It rounds an exact
ratio to binary64 in units of 2⁻¹⁰⁷⁴ and searches for the shortest decimal
that rounds to that value. It retains 1100 significant decimal digits and
whether any discarded digit was nonzero. Even halfway points between
subnormals need at most 1075 fractional digits. The domain theorem relates
the reader to `replayNumber`. The conversion itself is tested against the
compiler scanner and parsed property names by `probe_number_keys.mjs`.

Use `Full.Node.itemsAt` when the distinction between absent and empty lists,
inner byte ranges or trailing commas matters. In a parameter list, a question
mark starts optional ordering. A default alone does not. In ambient signatures
a final rest parameter may have a trailing comma. A nested function ends the
search for an enclosing parameter initializer when checking `await` or `yield`.

The class checks compare decoded private names within each class. Static and
instance declarations share the private name space. A getter and a setter may
share a private name on the same side. Check overloads among siblings with the
same known spelling and staticness. Compare the signatures with the implementation
when present, otherwise with the first signature. Tests cover gaps, changed names,
multiple bodies, conflicting modifiers and missing implementations. Resolving
computed names from types and checking signature compatibility require semantic data.

The decorator checks use standard decorators. Parameter decorators from legacy
mode fail. Decorators may precede `export` or follow `export default`. Placing
them on both sides fails. Parentheses allow a decorator expression such as
`@(make().member)`. Decorator signatures and override resolution require types.

For type parameters, distinguish an absent list from an empty one and a default
from a constraint. Use the enclosing declaration to check variance and `const`.
The tuple checks track optional and rest elements across labels. The `readonly`
operator requires an immediate array or tuple operand. For `unique symbol`,
look through parentheses to find the enclosing declaration. Type predicates
must name a parameter in the same signature or use `this`. Checking assignability
of the asserted type requires type information.

Declaration files require a top-level modifier on classes, functions, enums,
namespaces and variables. In ambient contexts, a literal may initialize an
unannotated constant or readonly property. Leave possible enum references for
symbol resolution. For quoted modules, decode escapes before counting wildcards
or checking relative paths. Use the file's external module indicator and the
enclosing module to distinguish declarations from augmentations. Checking a
merge with a module defined in another file requires symbol resolution.

The import checks distinguish type-only clauses from individual type specifiers.
A deferred clause accepts a namespace binding. Static imports and import types
need string module names. A dynamic import accepts an expression and optional
second argument. In a type-only clause a resolution override needs the single
quoted key `"resolution-mode"` with value `"require"` or `"import"`.
For an obsolete assertion in an import type the diagnostic starts at the
inner opening brace. In a static import it starts at `assert`.

The full JSX rules read an opening tag once. The head ends at the end of the attributes.
The next alternative consumes `>` or `/>`. A closing angle always uses the JSX tag goal,
so the first equals sign of `<A/>===x` remains available to the expression parser.
The enclosing expression, child list or attribute selects the goal for the opening token.
Child text keeps its raw spelling. A quote immediately after an attribute equals sign
starts raw JSX text, while a quote after trivia starts an ordinary string.

`jsxNamesMatch` compares the shape and case-sensitive spelling of each tag component.
For `<A><B></A>` the missing closing tag points to B. The unary operand in `!<A/> < b`
allows a following comparison. An ordinary JSX root followed by a second root fails.
`make ts-tree-probes` compares the full tree, token goals, committed ranges and errors.
It also runs the angle ambiguity cases through EOF in TS, TSX, MTS and CTS, separating
later extension restrictions from parser diagnostics.

After building the TypeScript grammar, run `lake env lean --run ../tools/typescript/AngleCost.lean`
from `lean/` to measure the executable specification on repeated `<`, unclosed `<A>` tags and
nested generic arrows. The last column is elapsed microseconds for one run. In a single
ARM64 Spark run, 8, 16 and 32 nested arrows returning `<A/>` took 67, 133 and 276 ms
respectively. The same depths of unclosed tags took 6, 11 and 21 ms. These measurements
include interpreter overhead. Rust throughput is measured separately.

Class declarations and expressions share the rules for names, type parameters, heritage
and members. In `class implements {}`, the name is `implements`. In `class implements I {}`,
the class is anonymous. An export enables await in the heritage clauses and body after
the type parameters. `classModifiers_span` proves that the range starts at the first
decorator or modifier when one is present.

The class element rule reads modifiers once. It leaves `static` for a following block,
even across a line break. The body of that block enables await and clears yield and return.
A quoted constructor requires the decoded spelling `constructor` and a following opening
parenthesis. A quoted name followed by type parameters belongs to a method.
`run_property_name_word` distinguishes private names from ordinary names in both the
syntax tree and the derivation. `make ts-tree-probes` compares classes in TS, TSX and
declaration files, including inside async generators.

Function declarations, expressions and methods share four kinds determined by `async`
and `*`. A declaration keeps the enclosing context on its name. An expression name
adds its own yield and await flags. Parameters, defaults and the nested body take
their flags from the new function. Exported functions enter the await context after
the type parameters, including for parameter modifiers and the return annotation.
`functionEnd_hit` gives a block priority over automatic termination across a line break.
An expression always requires a body. Run `make ts-tree-probes` for the trees, token
goals, grammar marks and first parse errors in TS, TSX and declaration files.

The full grammar reads simple, parenthesized and generic arrow functions with or without
`async`. In TS, `<T>(x)=>x` is a possible arrow. In TSX the arrow probe declines that head
and accepts `<T,>`, `<T = U>`, `<const T,>` and `<T extends {}>`. A line break after
`async` disallows the modifier. The simple parameter keeps the outer context. Parenthesized
parameters and the body clear the outer yield context and take their await context from
the modifier. Run `make ts-tree-probes` for the trees, token goals and derivations.

In the middle of a conditional, an ambiguous arrow that takes a return annotation
must leave a colon after its body. `possibleArrow_rollback` restores the starting byte
and empty trace if that colon is absent. Thus `c ? (x) : y => y` has the arrow on the
right and `c ? (x): T => x : y` has the arrow in the middle. Definite heads such as
`(x: T)` and independent assignments inside arguments start with return annotations enabled.

The full statement grammar distinguishes `var`, `let`, `const`, `using` and `await using`.
The required same-line binding follows `using`. A newline between `await` and `using` is legal.
In `for (using of xs);`, `using` is the expression. In `for (using of=0;;);`, `of` is the binding.
In `for (let of xs);`, the compiler produces an empty declaration list with `isMissingList`.
Keep that case distinct from an ordinary empty list. `forHead_hit` locates the initializer
boundary and `forStatement_hit` ties the resulting node kind to the separator at that byte.
Only the declarators inherit the loop header's no-`in` context. Parentheses and the true
branch of a conditional restore `in`.

`ifStatement_nearest` rules out a following `else` when the current `if` has no else branch.
A line break after `throw` creates an empty identifier at the end of the keyword.
Keep this child in the raw tree and omit it from the scanner trace.
`clauseStatements_hit` requires each switch clause to stop before the next clause or the
closing brace. The compiler comparisons in `make ts-tree-probes` check statement derivations
in namespace bodies for TS, TSX and declaration files. Context errors such as a misplaced
return, duplicate defaults and multiple declarations in a for-of loop belong to later checks.

The type inventory separates the initial `type.number` and `type.reference`
from the full grammar's `type.conditional`, `type.function` and `type.constructor` entries.
It tracks the eleven primitive keywords, signed and unsigned literal types, qualified names,
type arguments and parameters, queries, prefix and postfix operators,
intersections, unions, inference and conditional types. Distinguish the
dot in `A.B` from the dot before type arguments in `A.<T>`. Only the
first creates a `QualifiedName`.
The inventory also covers tuples, callable and constructor types, predicates
and JSDoc-style syntax reachable from ordinary type positions. Both named
and unnamed tuple entries use `tuple_element_type`. Only a top-level
postfix nullable node can become an optional tuple element. In `[A | B?]`
the marker belongs to `B`. In `[(A | B)?]` it applies to the whole entry.
The `signature_return` rule distinguishes the arrow of a function type
from the colon of a return annotation. A bare name before `is` is a
predicate only in a `type_or_predicate` position.

The signature inventory reuses `parameter_list.parameters`, `annotation.colon`
and `initializer.equal`. The `this` parameter has a separate route from a
binding with optional rest, question mark, annotation and default.
Call and construct signatures own their trailing comma or semicolon.
An implicit terminator adds no bytes. Preserve all fifteen modifier
keywords and the positions of decorator groups before checking which
owners allow them. A constructor parameter property has the same tree
shape as a modified parameter in another signature. In an await context,
the compiler's special decorator branch for `@await` reports TS1109.
Outside that context `await` can be the decorator's name.

Tagged and ordinary templates have separate rules for their fragments.
The constructor's `member_expression` can accept a tag but must leave
the argument list for `new_expression`. The latter can omit its list.
Array and binding elements can be
elisions. Call arguments cannot. The `array_elements` and `property_list`
results contain the inner list. The `arguments` result also retains the
parentheses.
The unfiltered `ts-ast` comparison runs the implemented Rust parser rules at their
committed marks in every applicable dialect. It checks the reachable tree and the full
token trace including goals and leading trivia. Delimited lists have an outer range
including the delimiters and an inner range ending before trivia on the closing token.
Each rule spends one unit of depth. A miss restores the live token prefix.
`pending_functions.txt` and `pending_proofs.txt` are empty.
The arena accepts IDs through `u32::MAX` and stores them as opaque `NodeId(usize)` so
lookup needs no unmodeled conversion. The allocation proofs assume a wider `usize`.
The token trace exposes only its live prefix. Rewinding never revives discarded slots.

For the full grammar, select a `full::FileKind` with `full::file_name::of_name(path)`
and call `full::parse_source_file(src, kind, depth)`. The returned `full::SourceFile`
owns the arena, statement list and EOF. Start at `statements()` and follow node
IDs with `node(id)`.
The arena can also contain discarded alternatives and statements replaced during
an await reparse. The list ends before EOF trivia. The live tokens of `trace()`
include that trivia and reconstruct the original bytes. `full::FileError::Parse`
preserves syntax, lexical and resource failures. Pragma diagnostics come after
successful selection. Later syntax checks are a separate step.

`indicator()` and `module()` describe the selected tree. The import flags
come from the original pass. In a `.ts` file with
`await /import.meta/ + x; await(y);` the first pass sees a module.
Reparsing treats the apparent import as part of a regular
expression, so the final tree has no module indicator and still carries the
import-meta flag. A shared table summarizes each reachable subtree in both
dialects. The original trace records committed left-hand-side stops, import
types and statement ends. In `x < import.meta` a type-argument probe sets the
dynamic-import flag. In `x++ < import.meta` the update ends after the last
eligible stop, so that flag stays clear.

`parse_source_file_spec` relates the translated entry to `Full.parseFile`
under `U32.max < Usize.max`. `SourcePost.no_pending` rules out an unfinished
grammar call. `SourcePost.enough` excludes depth exhaustion at the Lean fuel
bound. Arena and token limits still apply. The differential probes in
`make ts-tree-probes` compare the root, statements, EOF, import flags,
indicator, reparse decision and token trace for all seven suffixes.

For the full parser, `full::checked::read(src, kind, depth, limit)` first calls
`parse_source_file` and preserves any file error. The check walks the selected
tree in preorder, including the root and EOF. It reads children through
`check_view`, which also reconstructs fields that share an arena entry.
The extra `limit` bounds the number of enclosing nodes on the traversal stack.
An exhausted stack returns `Error::Capacity`. A violation carries the priority
and UTF-8 byte range. Success returns the same source file.
`full_check_read_spec` relates the answer to `Full.parseChecked` with every check.

Use the original source bytes with `full::checked::run` and `Suite::new`.
The file stores spans into that input. The `read` entry keeps them together.
At each node `Suite::survey` reads the header once and passes it to `Suite::candidates`
and the checks that take it. A few checks still read their own. For a function, method
or constructor in a statement or member list, `recall` also keeps the start and name
fingerprint of each sibling. It holds one such list per level and reuses it for the
later siblings under the same owner. The overload check compares in full only the
siblings with the same fingerprint and the first one that starts after the node.
`Suite::candidates` collects operator, tuple and index signature issues,
one possible issue for each of the six signature and method groups and
at most one enum, JSX or angle issue at each node. `merge_local` compares
them with the current minimum in registry order. The stack limit applies
only to the traversal path. Looking for duplicate names in a long JSX
attribute list or examining rest elements in nested tuples can take
quadratic time.

The field order comes from Lean. Run `make ts-generate` after changing the
layout or the correspondence in `tools/typescript/check_layouts/variants.map`.
The generator writes the Rust tags and ordinary field readers, the Lean role
list, and the proofs for ordinary fields. Keep the custom readers and proofs
for forwarded fields, absorbed type arguments and synthetic children in sync.

`tools/typescript/check_choices/ChoiceCatalogue.lean` reads the priorities
from `Full.syntaxChecks`. `make ts-generate` writes the Lean groups and
registration proofs, Rust issue constructors and their witnesses. The
constructor check also gets its Rust implementation from `ChoicePlan.ctorPlan`.
The other five implementations and their `FullChoice*Body.lean` proofs are
handwritten. `make ts-grammar` detects stale, missing and untracked outputs.

An object method failure suppresses the generator diagnostic at that same
node. A class method can report both issues. Keep both candidates even if
the star wins by byte position. Likewise, a rest parameter in a setter can
trigger both a parameter and an accessor diagnostic.

For the initial grammar, `parse(src, mode)` returns a tree through EOF or a parser
error. `parse_checked(src, mode)`
adds the source-local checks on reachable nodes and preserves the exact tree on success.
Both validate the entire source as UTF-8 once before parsing. The first malformed sequence
is a lexical error at its leading byte, even after invalid syntax or inside a comment.
The low-level scanner and individual grammar rules work on byte ranges without this pass.
`CheckedError::Parse` preserves parser failures, including resource limits.
`CheckedError::Check` carries a later violation. The first check compares JSX attribute
spellings within each tag and reports the smallest byte offset across the file.
`Initial.parseFile` and `Initial.parseChecked` use a proven fuel bound. Rust uses a provisional
depth budget of 64. The file equivalence proofs assume sufficient room and no depth
exhaustion. The totality proofs account for both limits under `U32.max < Usize.max`.
See the [first slice measurements and proof templates](plans/2026-12-20-typescript-first-slice.md)
for the exact scope, stack measurements and cost of speculative parsing.

The translated Rust `scan` agrees with `Initial.scan` at every byte offset for both modes
and all ten lexical goals. This covers leading trivia, Unicode names and escapes,
all 84 words, private names, numeric literals, BigInts, ordinary quoted strings,
template fragments, regular expression boundaries, punctuation, JSX text and raw
attribute values, plus JSDoc module namepaths. The number scanner takes
a leading dot only when the next byte is an ASCII digit. `numberLead_iff` proves
that this dispatch test and the numeric grammar agree.
The parser accepts `NumericLiteral` tokens
under its original `primary_expression.integer` ID. The `primary_expression.bigint`
alternative produces a separate `BigIntLiteral` leaf and preserves the raw spelling.

`make ts-goals` checks the compiler comparison's goal list against Lean's
`goalNames` and requires a sample for every kind in `tokenKinds`. The current
ten goals return 157 kinds including EOF. The two remaining spellings,
`#` and backtick, are tested as incomplete private names and templates.
The comparison requests each sample at EOF, after trivia and next to a
competing token. It also checks keyword extensions and every punctuation
prefix pair. For JSX children it tests the same bytes from the start of
the trivia and from the first byte after it.

`make ts-scan ONLY=goals` exercises all ten goals in two TSX files and retries
selected offsets under another goal. In the namepath file, scanning at byte 18
returns either `module` or `module:pkg.T`. In the first file, at byte 19 ordinary scanning skips a line
comment through EOF. The JSX child goal keeps the two slashes as text and
stops at the expression brace. The requesting production selects each goal.
The scanner carries no mode changes from the previous token. A lookahead
never records tokens, and a failed speculative read leaves the same byte
available for another goal. Only the file boundary commits EOF.

`scan_correct` covers the token or diagnostic at every byte offset.
`scan_valid` proves that trivia and the token cover consecutive ranges
from the requested byte and that a non-EOF token advances. EOF has zero
width at the source length and can own trailing trivia. `scan_at_end`
proves that a read starting exactly there always succeeds with EOF,
plain flags and no trivia, even for a template continuation or JSX child.

The scanner handles malformed literals, escapes, delimiters and trivia
under the requested goal. The following decisions belong to later
productions and checks in the [plan](plans/2026-12-19-full-typescript-grammar.md).

| Batch | Responsible stage | Decisions still needed for the full grammar |
|---|---|---|
| 18–19, 34, 59 | Parser | Module reparse, directive prologues, restricted line breaks and semicolon insertion |
| 22–33, 43–51 | Parser | Identifier roles, regex or division, template escape policy, type splits and expression continuations |
| 52 | Type parser | Audit the type grammar and all its callers |
| 60–65 | TSX parser | Tag pairing, name restrictions, container boundaries and ambiguous generic heads |
| 66–67 | File checks | First violation, strict names, labels, jumps and control flow |
| 68–69 | Expression and declaration checks | Assignment targets, resource bindings, parameters, class members, modifiers and decorators |
| 70 | Type, module and TSX checks | Type and declaration restrictions, file suffixes, attribute and container rules beyond duplicate names |
| 71–73 | Regex checks | Pattern, groups, references, flags, escapes, classes and Unicode sets within the scanned literal |
| 74–76 | File entry points and comparisons | Compose checks and repeat trace and tree comparisons on the expanded grammar |

`tools/typescript/probe_namepath.mjs` exercises JSDoc-style syntax reachable
in ordinary TS and TSX files. In `type T = function(module:pkg.T, number): void`
the compiler's `JSDocNamepathType` has a range but no token children.
The `jsdocNamepath` goal records a single token from the keyword through the path.
The first token after `module` uses ordinary scanning with one leading
asterisk skipped after a line break. A comma, closing brace or EOF here
leaves the keyword alone. After any other token, `jsdocPathRun` takes
raw text through the byte before a comma, closing brace, ASCII horizontal
space or EOF. A closing parenthesis, hash or backtick can belong to the path.
The parser rejects horizontal space at that boundary. JSDoc comments stay trivia.

The compiler can skip one standalone `*` after a line break while reading
a JSDoc parameter type. It has already scanned the first token when this
mode begins. For example, `function(\n*)` has an all-type parameter and
`function(T |\n* U)` has a union parameter. A nested parameter inherits
the outermost entry position. After the optional `=`, the enclosing
mode controls the next read. In `function(T\n* )` the closing parenthesis
has already been scanned, so the star falls outside the parameter and list spans.

`Form.jsdoc` retains both tokens in the trace and combines their leading
trivia for line-break decisions. The original trace must replay on the
original source. For tree comparison, `tools/typescript/jsdoc_trace.mjs`
checks each skipped star with the compiler scanner, replaces it with one
space and checks the compiler trees for matching ranges. If the next token
is another standalone star, the comparison replaces the verified trivia
before that token with same-width horizontal spaces so the second parse
keeps the star. An identifier
after a skipped star can have its full start moved to the token itself.

The path reader distinguishes literal identifier parts from the parts after
the first escape. Only the former can include hyphens. In `module:x\u{30}`
the brace closes a valid identifier escape. In `module:\u{30}` the digit
cannot start an identifier, so the brace ends the path. For a final hyphen
the comparison scanner appends a comma outside the input to prevent the
pinned compiler's identifier loop from stalling at EOF.
The pinned compiler accepts `function(number): void` as a type. In
`function(x: number): void` it reports TS1005 at the colon after `x`.
Only `this` and `new` have a named parameter form in this syntax.

Lean groups ordinary punctuation by its first byte in `punctuatorTails`. Each group
has at most six tails in decreasing order of length, with ties allowed.
`punctuatorCollisions` lists the 45 proper prefix pairs. The `type_open`, `type_close`
and `type_prefix` alternatives name the full punctuation spelling before splitting.
Each sample checks the consumed byte separately from its lookahead. The compiler probes in
`tools/typescript/probe_punctuation.mjs` exercise all 61 fixed
punctuation spellings. Ordinary scanning treats a backtick as a template opener and
`#` as a private name prefix. In ordinary scanning only TSX joins `</`, and both modes leave
the slash for a block comment in `</*`. A decimal digit immediately after `?.`
leaves the dot for the number.

`make ts-punct` generates all 58 × 58 ordinary pairs in TS and 59 × 59 in TSX from Lean.
It compares Lean and Rust with the compiler at both the normal and type delimiter
boundaries. `punctuator_suffix` proves that the two translated Rust readers agree
on misses and that a split leaves the unconsumed bytes before the original suffix.
The low-level punctuator rule sees a slash at the start of a comment. Outside
JSX child text the scanner consumes that comment as leading trivia before trying punctuation.

In a type, the compiler can take one byte of `<<`, `*=` or `??` and leave the rest
for a fresh scan. The `*=` rescan reports `EqualsToken` for the raw `*` in
`let x:*=1;`. The compiler's `getChildren()` can omit that byte and the first
byte of the other two splits. `compareTrace` accepts a gap only at the corresponding
type node or type argument list. The ordinary scan must straddle the gap's end
with the exact two-byte spelling. The trace must still include the first byte
under the type delimiter goal, with all its leading trivia. See
`tools/typescript/probe_type_splits.mjs`. Each type close in
`let x:A<B<C<T>>>=v;` consumes a single `>`. Expression lookahead can instead
rescan a whole shift or comparison operator.
`make ts-scan ONLY=punctuation` checks the same offsets under different goals,
including the bytes that follow a split, JSX tag boundaries and division assignment.

The compiler's regex rescan starts one byte after the opening slash, even in `/=x/`.
It tracks a single character class. The first unescaped `]` ends that class even
in a nested Unicode set. Flags extend through literal identifier parts. A Unicode
escape after the closing slash starts a new token. `tools/typescript/probe_regex.mjs`
checks those boundaries, including TS1161 at the opening slash on a line break or EOF.
`probe_regex_checks.mjs` compares the same token before and after the compiler enables
pattern and flag diagnostics. These later errors do not change the token's extent.

Lean's `regexpLiteral` skips comment openers and records the closing slash separately
from the end of the flags. `regexpLiteral_longest` bounds every run of body steps
and flag characters. `regexpLiteral_rebuild` proves that the opening slash, body,
closing slash and flag ranges reconstruct the original bytes.
`regexp_literal_boundary` proves those same span, length and reconstruction
properties for the translated Rust reader. `make ts-regex` compares the five
Lean and Rust readers with the compiler in both dialects. It also tests misses,
invalid positions, malformed byte sequences and errors deep inside a literal.
The offset for an unterminated body, class or escape is the opening slash.
After leading trivia, the `regex` goal uses this reader for both `/` and `/=`.
`jsxChild` keeps those bytes in text. The remaining goals read them as punctuation.

After parsing, `Regex.diagnostics` reads each reachable literal inside the two
ranges determined by the scanner. `Regex.body_before_slash` bounds all body
units by the closing slash. Both UTF-16 units of an astral scalar retain the
same UTF-8 byte range. Legacy atoms consume one unit. Unicode atoms consume a
scalar. When a compiler diagnostic ends inside a surrogate pair, the regex
comparison includes the complete source character.

Read flags first. The first accepted `u` or `v` selects the mode even when later
flags conflict. Only `i`, `m` and `s` may change in a group. `Regex.step_progress`
and `Regex.disjunction_stop` account for empty alternatives and nested groups.
Legacy lookahead allows quantifiers. Lookbehind never does. Compare decimal
counts after binary64 rounding. Check references after collecting all captures.
The pattern checker does not run a regex engine or validate constructor strings.

Rust's `check_regex` rescans the literal, reads the flags and then the body, and keeps
the smallest issue in a `Log` while it goes. `Seen` in `Check/RegexLog.lean` relates
that log to the Lean list of diagnostics, including the suppression of consecutive
errors at one start. `literal_problem_spec` gives the first issue of a literal and
`check_regex_spec` covers all 43 alternatives in the six `regex_` rules. Those rules share
this one function in the ledgers. Groups and nested Unicode sets use explicit stacks,
so nesting does not consume the Rust stack. `gen_properties.mjs` writes
`check/regex/property_data.rs` from `Regex.PropertyData`. Looking up a group name
compares it with every visible name and can take quadratic time in the number of groups.

`make ts-checks` runs `probe_regex_properties.mjs` on all spellings in
`Regex.PropertyData` and `probe_regex_patterns.mjs` on the scanner cases and
pattern combinations. Compare the raw errors in scanner order, including
repeated offsets. The later check suppresses consecutive errors at the same
start. The file selects the earliest remaining byte across the body and flags.
`Regex.diagnostics_bounds` proves that every such range stays inside the literal.

The capture name `a\u0062c\u{64}` retains the literal `c` under the same decoding
rule as identifier names. The pinned compiler sees `abd`. Both files under
`resources/differences/regex` parse. The reference `\k<abcd>` passes in Lean and
gets TS1532 in the compiler. The reference `\k<abd>` has the opposite result.

`scan_normal_ne_regex` rules out a regex token on an ordinary scan.
`scan_regex_miss` proves that after a successful ordinary scan, only a slash
or slash assignment needs another scan to detect a regex or its lexical
error. The token can still differ between goals. For example, the regex
goal reads only the first `>` of `>>=`.

The template probes in `tools/typescript/probe_template_spans.mjs` and
`probe_template_escapes.mjs` use the pinned compiler. Its first scan at a
backtick preserves malformed escape spellings and sets `ContainsInvalidEscape`.
Untagged expressions rescan these escapes with diagnostics enabled. Tagged
templates keep the spellings. A literal type with no substitutions also keeps
them, while a template type with placeholders reports the errors.

At the end of a substitution the compiler rescans the closing brace as the
first byte of a middle or tail. A comment before that brace is leading trivia.
The same text after it belongs to the literal. Each fragment keeps its raw
line endings. The cooked value turns CR and CRLF into LF and removes escaped
line endings.

Lean's `templateLiteral` reads from a backtick or a continuation brace.
The first scan at a backtick defers malformed escapes until a delimiter is found.
An untagged continuation reports the first error immediately. In a tagged
template, `templateEscape` keeps the offending bytes and `TemplateLiteral.flags`
records the first issue. `templateLiteral_replay` reconstructs the cooked UTF-16
units from the body range. `templateLiteral_braces` proves that each brace
delimiting a substitution belongs to exactly one fragment when the surrounding
ranges cover the rest of the source.

Rust's `scan_template_literal` records the span, opening and closing delimiters,
escape flags and first issue in one pass. `scan_template_literal_spec` and the
four fragment proofs cover the raw bytes, brace ownership and the cooked
UTF-16 value recovered by repeated calls to `replay_template_unit`.
`make ts-templates` compares Lean and Rust with the compiler in both dialects,
including all combinations of fixed, braced, hex and invalid escapes in each
fragment kind. It checks the recovered byte range for each three-digit decimal
escape prefix against the compiler's diagnostic span.

At a backtick, `templateStart` reports invalid escapes. `jsxChild` reads a
backtick as text. The other goals allow invalid escapes on the initial scan.
At a closing brace, only `templateContinuation` and
`taggedTemplateContinuation` resume a template. The latter preserves invalid
escapes. Trivia before the brace belongs to the resumed token. If the brace
is missing at EOF the scanner returns EOF and the parser must diagnose the
missing delimiter. An unfinished tail of plain text gives TS1160 at EOF.
Run `make ts-scan ONLY=template` for nested templates, type placeholders,
competing goals and errors. The initial parser does not yet accept templates.

Lean's `whiteSpaceCodes` covers ASCII and Unicode whitespace, including U+0085, U+200B
and U+FEFF. `spaceRun` returns the exclusive byte end of the longest consecutive run.
Lean's `spaceCursor` and Rust's `space_run` implement that same rule in leading trivia.
U+0085 keeps type arguments on the same line. LS and PS break the line even inside a
block comment. `make ts-ast ONLY=space` exercises these cases.
`lineTerminatorCodes` lists the four single terminators LF, CR, LS and PS.
`lineTerminatorSequence` also matches CRLF and takes
the longest match, so CRLF counts as one sequence.

Lean's `sourceStart` handles an initial UTF-8 BOM as the start of a whitespace run.
A hashbang (`#!`) must start at byte zero. Its span ends before the first terminator
or at EOF. After a BOM the hashbang is misplaced at byte 3, matching the compiler
when the input text preserves the BOM.

Lean's `conflictMarker` recognizes seven identical `<`, `|`, `=` or `>` bytes at the
start of a line. A following byte is required and must be an ASCII space except
after `=`. The diagnostic spans the seven marker bytes. Indentation, a BOM or U+0085
immediately before a marker prevents a match. `make ts-ast ONLY=conflict` checks the
first TS1185 diagnostic's exact byte range and markers inside comments or hashbangs.
JSX text has its own scanning rules.

`Initial.triviaStep` and the translated `scan_trivia` return one whitespace run, line
terminator sequence, single-line comment, multi-line comment or initial hashbang.
An initial BOM belongs to the whitespace run. A conflict marker, misplaced hashbang or
unterminated block comment reports an error. A miss leaves the next token untouched.

`singleLineComment` stops before a line terminator or at EOF. `multiLineComment`
includes the first closing pair and reports an unterminated comment at EOF.
Both allow NUL in their bodies. `scan_line_break_iff` proves that a scanned token's
preceding-line-break flag exactly detects a complete line terminator in its leading
trivia, including inside a block comment.

The compiler accepts NUL in strings, comments and JSX text. An ordinary source NUL
is `unexpectedByte` (TS1127). In both modes the scanner reads `<!--` as `<`, `!`, `--`
and `-->` as `--`, `>`. At statement start `<!--x` gets TS1110 in TS and TS1109 in
TSX. Both modes accept `x<!--y;` and `x-->y;` as expressions.
`tools/typescript/probe_trivia.mjs` checks the compiler's answers.

Lean's `jsxDelimiter` chooses between `</`, `<` and `{` in child position.
It takes `</` even in `</*`. A conflict marker starting with `<` is TS1185
when reached inside a text run. At the start of a child the delimiter wins.
`jsxText` preserves spaces, line endings, entities and comment spellings.
Raw `}` and `>` give TS1381 and TS1382 at the offending byte.

After an opening tag or expression, `jsxText_whitespace` proves that the
Lean flag is true exactly when the text consists entirely of whitespace
and includes a line break. A direct scan at byte zero also models the
compiler's use of UTF-16 position zero to mean no non-space seen yet.
It flags `x\n` and `π\n` as whitespace and treats `🍐\n` as ordinary text.
See `tools/typescript/probe_jsx_text.mjs` for both starting positions.

Immediately after an attribute's equals sign, `jsxAttributeString` reads
raw bytes through the first matching quote. Escapes and entities keep their
spelling, and line breaks are legal. With a space or comment before the
quote the compiler falls back to ordinary string scanning.
`tools/typescript/probe_jsx_attributes.mjs` checks both values and spans.

`make ts-jsx` compares Lean and Rust with the compiler in both dialects.
Each request checks the delimiter kind and end, the raw quoted span,
the child text span and whitespace flag, or the first error and byte offset.
Malformed bytes and invalid positions go directly to Lean and Rust.
`jsx_text_boundary` proves that a successful Rust read stops before the
next child delimiter or at EOF. `jsx_text_error` identifies the first
failing step after a sequence of valid characters.

Run `make ts-scan ONLY=jsx` to compare lexical goals at tag, attribute,
child and expression boundaries. Use `jsxTag` for hyphenated names.
`jsxAttribute` uses raw string rules only for an immediate quote.
`jsxChild` starts at the requested byte without scanning leading trivia.
In `<A>{/*x*/} // </A>` the block comment belongs to the closing brace
and the four bytes after the brace form a single `jsxText` token.
`scan_jsx_resume` proves that every successful Rust child scan starts
at the requested byte and has empty leading trivia. For any adjacent pair
in a successfully parsed file, `trace_adjacent` proves that scanning at
the first token's end under the second token's goal reproduces the second
token exactly. The initial parser still accepts only self-closing JSX
elements with expression-valued attributes.

The independent identifier data in `Spec.TypeScript.Lexical.UnicodeData` comes from
[Unicode 15.1.0 DerivedCoreProperties.txt](https://www.unicode.org/Public/15.1.0/ucd/DerivedCoreProperties.txt)
under the [Unicode license](crates/seedbed_typescript/grammar/LICENSE-UNICODE).
`ID_Start` and `ID_Continue` have 660 and 769 merged inclusive ranges. Keep these
separate from Python's XID tables. Lean checks the bounds, ordering and scalar counts.
To reproduce the import from the original file, run
`python3.14 tools/typescript/import_unicode.py DerivedCoreProperties.txt | diff -u lean/Spec/TypeScript/Lexical/UnicodeData.lean -`.
The importer checks the file's SHA-256 digest before emitting Lean. Normal builds use
the committed Lean lists and need no copy of the upstream file.

`identifierStartCode` adds `$` and `_` to `ID_Start`. `identifierPartCode` adds `$` to
`ID_Continue`, which already includes `_`, ZWNJ and ZWJ. Lean proves the ASCII branches
give the same answers as these definitions. `make ts-unicode` compares Lean, the two
compiled Rust predicates and the compiler's ordinary ESNext identifier predicates
at every code point. `is_identifier_part_of_start` proves that every start is a valid
continuation in the translated Rust.
Run `make ts-generate` to rewrite `crates/seedbed_typescript/src/scanner/unicode.rs`
from Lean. The Rust lookup selects one slice of at most 100 ranges before searching
it. This keeps the translated array length proofs within Lean's recursion limit.

`unicodeEscape` takes exactly four hex digits after `\u` or a nonempty run in braces
with value at most U+10FFFF. Leading zeros have no fixed limit. `identifierStart`
and `identifierPart` distinguish literal and escaped characters and retain the escape form.
Neither accepts a surrogate. A braced escape with no closing brace reports TS1126 at EOF
or TS1199 before the next character only when the decoded value fits that position.
Otherwise the identifier stops before the backslash.
`make ts-unicode` also compares both single-character reads and the general escape
reader at byte zero and after an astral character in a comment. The compiler scans
escapes inside string literals to test values outside the identifier character classes.
Malformed UTF-8 and offsets past EOF go directly to Lean and Rust.

Preserve each literal character between escapes in identifier names, following
[ECMAScript IdentifierCodePoints](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html#sec-static-semantics-identifiercodepoints).
The [TypeScript 6.0.3 scanner](https://github.com/microsoft/TypeScript/blob/v6.0.3/src/compiler/scanner.ts)
drops the middle letter in `\u0061b\u{63}` and `\u0069z\u{66}`. We expect the identifiers
`abc` and `izf`. The compiler sees `ac` and the keyword `if`, respectively.
`tools/typescript/probe_mixed.mjs` checks the compiler results for both files in
`resources/differences/identifier` and the intact values in string literals.

`identifierName` reads one start and the longest run of continuations.
`privateIdentifier` retains the initial hash in the decoded name. The JSX reader
also accepts literal hyphens after the first character. Each unit keeps its decoded
scalar, exclusive byte end and escape form.
Rust's `scan_identifier_name`, `scan_private_identifier` and `scan_jsx_identifier`
store the source span, escape flags and a compact keyword key. `replay_unit`
recovers each unit in order from that span. `NamePost` proves exact agreement
with Lean, including errors and misses. `Spells.unique` proves the source
and span determine the entire sequence without allocating a decoded string.

`Spec.TypeScript.wordTable` lists 36 reserved words, 9 future reserved words and
39 contextual words. `keyword` covers the first two classes and `contextualWord`
the third. Both look up the entire decoded name, preserving its span and escapes.
Each spelling has its own grammar alternative and a checked lexical sample.
Rust's `scan_keyword` and `scan_contextual_word` search the same table in
`src/scanner/words.rs`, generated by `make ts-generate` from Lean. Keys encode
up to eleven lowercase ASCII letters in base 32 with an initial digit of one.
Any other name gets key zero. `wordKey_matches` proves that comparison with
a keyword key is equivalent to comparing the full decoded name. `words_valid`
checks the order and contents of the translated table. The reader proofs cover
the token kind, word class, escape flags, source span and decoded sequence.
`make ts-words` exercises the plain spelling and both escape forms on the first
letter of every word. It compares all five readers on 456 inputs, including
nonzero byte offsets, JSX hyphens, private names and near misses. The two
mixed escape differences use the recorded decoded values. Malformed UTF-8
and offsets beyond EOF go directly to Rust and Lean.

`Initial.nameLexeme` and Rust's `name_lexeme` carry the fixed and braced escape flags
through `scan` and the token trace. The ordinary goal reads `#if-x` as the private
identifier `#if`. The JSX tag goal reads all five bytes as one identifier. Both
report `#1` at the hash. `make ts-scan-probes` checks all 84 words in both dialects
after a comment and a line break, including both escape forms.
A JSX tag or attribute name containing an escape is a syntax error at the name's
first byte (TS17021). In `<this this={1}/>` the tag is a `ThisKeyword` node and the
attribute name is an `Identifier`. Both tokens keep the `kwThis` kind.

`Initial.NameRole.accepts` distinguishes ordinary names, property names and
generic type references. All three accept identifiers. They also accept 48,
84 and 61 word tokens respectively. The grammar keeps the scanned token's
original kind and flags. Run `make ts-generate` to update `src/name_role.rs`.
`NameRole.accepts_spec` proves agreement for every translated role and token
kind. `make ts-words` compares the roles with compiler parses of each word.
The Rust generator and the tree comparison tools read the same role flags from
`tools/typescript/Tokens.lean`.

The full grammar's `identifier_reference` and `label_identifier` rules exclude
`await` in async functions and `yield` in generators. Both exclusions apply in
async generators. At parse time `binding_identifier` still accepts all 48
ordinary word tokens. The parser's `property_identifier` accepts all 84 after
a dot. The separate `private_name` rule keeps the leading hash in its decoded
value. The lexical rules are `identifier_name` and `private_identifier`.
`make ts-tree-probes` runs each parser rule at the byte before its leading
trivia and compares the selected compiler subtree, flags and token trace in
ordinary, generator, async and async generator functions in both dialects.

A type annotation can use `if<T>` as a reference. At the start of each type
argument, `Initial.typeArgument` excludes reserved words used as reference names.
`Box<if<T>>` and `Box<T, class>` fail this check. `Box<type, as>` passes.
`typeArgumentName` checks `await` and `yield` in the caller's context before
`within .type` clears both restrictions. An async generator accepts
`f<Box<await,yield>>(x)` but rejects `f<await>(x)` and `f<yield>(x)`.

After parsing through EOF, `Initial.finishFile` checks reachable nodes in preorder.
The first escaped syntax keyword (`const`, `if` or the primitive type `number`)
produces `syntaxError` at the keyword's first byte (TS1260). The spelling
`n\u0075mber` is legal as a binding or dotted property. Dotted properties also
allow escaped reserved words such as `obj.\u0069f`. On well-formed trees,
`first_keyword_escape_spec` proves that Rust reports the same optional byte
offset as Lean's `firstKeywordEscape`. For a successful Rust parse,
`syntax_keywords_plain` proves that when an identifier at a reachable node's
start spells its syntax keyword, both escape flags are false.
Run `make ts-ast ONLY=keyword` for the keyword escape fixtures.

Lean defines 24 alternatives across ten numeric rules. `numericLiteral_none_iff`
identifies the two starts, a decimal digit or a dot followed by a decimal digit.
`numericLiteral_longest` proves that no successful scan of a source prefix at
the same byte can reach farther. `numericLiteral_error` and the component theorems
identify the first failing part. `digits_error` characterizes each separator error
by the valid digits before it and the bytes at the first malformed separator.

`scan_numeric_literal_spec` and `scan_bigint_spec` prove agreement on every input and
byte offset. Every goal except `jsxChild` uses the same numeric rule.
In `1..x` the first dot
belongs to the number and the second starts property access. A dot followed by a
decimal digit starts a fraction. Tree projection reads the original span to recover
the radix, separator and exponent flags, preserving the spelling even if the compiler
rounds the value.

`make ts-numbers` compares Lean's `numericLiteral` and `bigint`, Rust's `scan_numeric_literal`
and `scan_bigint`, and a fresh compiler scan at the requested byte. The comparison checks
the end, radix, separators, fraction, exponent sign, BigInt suffix and first error.
A leading sign belongs to the parser. After a minus the
compiler can move TS1121 back one UTF-16 unit, even into trivia. The fresh scan starts
at the zero. A leading zero followed by octal digits gives TS1121. A run containing
8 or 9 gives TS1489 unless a malformed fraction or exponent reports an error first.
At EOF `0x` gets TS1351 at the x. With a third byte in `0x;` the prefix commits and
the missing digit gets TS1125 at the semicolon.

All three scanners reject the files in `resources/differences/number`. In `1.0n\u{61}`
and `1e0n\u{61}` Lean and Rust retain the full following identifier `na` and report
`identifierAfterNumber` at byte 3. TypeScript 6.0.3 drops the initial n while
decoding the name and treats the one-unit result as a BigInt suffix. It reports
TS1353 and TS1352 respectively at byte zero. The probes check both answers.

`make ts-oracle` exercises both quotes in ordinary string literals. The compiler
accepts isolated surrogate escapes such as `\uD800` and keeps the UTF-16 code unit.
Raw LS and PS remain in the value. A backslash followed by a line terminator
sequence contributes no units. A raw CR or LF ends an unterminated string.

Lean defines 19 alternatives across six ordinary string rules. The two
`legacy_escape` alternatives identify the exact extent of an invalid escape.
`escapeSequence` reports TS1487 for octal and TS1488 for a leading 8 or 9,
both at the backslash. The escape `\0` is legal when no decimal digit follows.

`make ts-strings` compares Lean's `stringLiteral`, Rust's `scan_string_literal` and
the compiler in both dialects. Each successful read checks the byte range, delimiter,
fixed and braced Unicode flags, hex escape flag and every decoded UTF-16 code unit.
The Lean probe reconstructs the original spelling from both quotes and every
character span. It also decodes the interior again with `replayString`. Rust stores
the span, delimiter and flags. The probe calls `replay_string_unit` until it reaches
the closing quote. `scan_string_literal_spec` proves that these calls recover the
entire value and that the spans reconstruct the raw bytes. On failure the first
diagnostic and its byte offset must agree. Malformed UTF-8 goes directly to both
byte readers.

Outside JSX child text and immediate quoted attribute values the scanner
reads ordinary strings at a quote. A `StringLiteral` token
keeps the fixed and braced Unicode escape flags. The full literal reader also
reports hex escapes. A continued line inside a string does not count as a line
break in its leading trivia.

`primary_expression.string` produces a `StringLiteral` leaf in either dialect,
including inside JSX expression braces. The tree comparison checks its raw spelling,
the value as a list of UTF-16 code units, the absent `singleQuote` field and
`hasExtendedUnicodeEscape`. Run `make ts-scan ONLY=string` for lexical goals and
`make ts-ast ONLY=string` for complete files.

Keep raw spelling and decoded value available for directives. In the compiler probes
in `tools/typescript/probe_directives.mjs`, `"use strict"; let eval = 1;` gets TS1100
and `"use \x73trict"; let eval = 1;` passes. Inside a function with a default parameter,
both spellings give TS1346 and TS1347. All three diagnostics come after parsing.

`Spec.TypeScript.lexicalBodies` projects alternative IDs and exclusive byte stops from
the executable Lean scanner specification. The kernel checks each sample against both.
Declare token kinds in `lean/Spec/TypeScript/Token.lean`. Run `make ts-generate`
to update the Rust `TokenKind` enum in `src/token.rs` and the `name` function
in `examples/ts_scan.rs`. Only these two declarations are generated in those files.
The Lean bridge checks the translated constructors against the specification
by name and order before building the mapping.

Lean defines `source_character.scalar` and the `utf8_sequence` alternatives `ascii`,
`two_byte`, `three_byte` and `four_byte`. The translated Rust `scan_utf8_sequence` returns the
scalar and its width. `scan_source_character` returns the scalar and the next byte offset,
with distinct results for EOF, an invalid offset and malformed UTF-8. `validate_utf8`
checks the suffix from that offset. Its proof identifies the first malformed sequence
after a valid prefix, including in comments.
The compiler's `sys.ts#readFile` can replace malformed UTF-8 during decoding. Lean rejects
it at the first malformed sequence. In-memory sources preserve the initial BOM for byte offsets.
The valid UTF-8 sequence `EF BF BD` encodes U+FFFD. When this character starts an
ordinary token the compiler reports TS1490 at byte zero, even after leading trivia.
Lean and Rust return `nonTextFile` at zero. An escaped spelling or a failed private name
still gives `unexpectedByte` at the backslash or hash. A literal U+FFFD is data in
comments, strings, regex bodies, templates and JSX child text.
Run `make ts-ast ONLY=replacement` for both accepting and rejecting files.
`make ts-utf8` feeds decimal bytes directly to Lean and Rust and uses Python's strict decoder to check
the first scalar, its byte width, the next offset and the first error in the whole suffix.
It also tests malformed files in both modes through the raw and checked parsers.

Keep rule and alternative IDs, dialects and batch owners in `Spec.TypeScript.Inventory`.
The `ts` dialect includes declaration files, `.mts` and `.cts`. The `tsx` dialect enables JSX.
`Spec.TypeScript.FileKind` distinguishes the seven file kinds used by the full grammar.
`ofName` uses the adapter's lowercase suffixes. A `.ts` basename containing `.d.` is a
declaration, including `style.d.css.ts`. For `.mts` and `.cts` only the exact suffixes
`.d.mts` and `.d.cts` count. Both module suffixes retain the later restrictions on
angle assertions and ambiguous generic arrows, including in declaration files.

The compiler probes in `make ts-file-kinds` compare `await(x);` with
`await(x); export {};`. The export makes the file an external module under the
pinned profile. Only the nonambient files change from a call to an await expression.
`reparseAwait` takes both the source's external module indicator and a possible
top-level await. The initial Rust entry points still take the two scanner modes.

`Context.root` is the script context used by the initial parser proofs.
`Context.forFile` takes the external module indicator and starts with
the await flag clear. Keep the original `FileKind` for later suffix checks.
`Context.enter` changes the
flags for a nested production and preserves the scanner mode and module
indicator. The outer context remains available when the production returns.

`Initial.AwaitCursor` retains original statements or selects a second pass in
await context. In an external, nonambient file, a possible top-level await
starts a reparse unless the statement already has await context. Resume
at the next unflagged statement when a new statement ends at its start,
including leading trivia. On overshoot advance the target once and continue
reparsing. In `await(x);y;export {};` only the first statement changes context.
In `await\nx;y;export {};` all three final statements do.

`make ts-file-kinds` compares the cursor with two compiler parses per file.
The first disables module detection. The second uses the pinned profile.
The probe supplies the module indicator from the first tree, that pass's
marks and the final statement ends in bytes. In `await /import.meta/ + x;`
the first tree contains two divisions and a module indicator. A nonambient
file gets a second pass in which the divisions and indicator become a
single regex. The final tree is a script. No third pass follows.

`Full.parseFile` computes the marks from the first tree, including identifier
spellings, exclusions for names and nested scopes, and each statement's start
before leading trivia. On a first-pass error in an ordinary file, the parser tries
the statement with await enabled. If it succeeds, it keeps the original error
until the module decision. A script still reports the error. A module can replace
that statement. This covers `await /x/; export {};` without exposing a recovered
tree. The parser stops at an error that neither interpretation resolves.

`SourceFile.origin` identifies retained and replaced statements. The reachable
nodes come from the selected statements and the file and EOF nodes.
`SourceFile.rebuild` proves that replaying the committed tokens, including
trivia before EOF, recovers the source. After building the full specification,
run `node tools/typescript/probe_full_tree.mjs files` to compare the first-pass
markers, selected ranges, final trees, module indicators and scanner traces in
all seven file kinds.

The compiler can also set an import hint during a failed lookahead.
In `x < import.meta` both import flags are set even though the final tree
has no dynamic import. `Full.moduleIndicator` takes the first explicit
top-level indicator or, in its absence, the first reachable `import.meta`
in preorder. It replays the identifier span, including escapes. The
predicate `Full.Node.explicitModule` recognizes top-level static imports,
export declarations and assignments, external import-equals references
and declarations carrying the export modifier. An internal alias such as
`import X = A.B` requires that modifier to count. Neither a dynamic import
nor `export as namespace Lib` alone selects a module. `make ts-tree-probes`
compares the statement trees and selected byte range across all seven suffixes.

The `file` result kind records operations on a file's trivia or tree. Each
`Full.FileBody` carries a sample for every alternative in inventory order.
`Full.filePragmas` reads triple-slash references and AMD directives from the leading
comments without removing them from the token trace or opening referenced paths.
`pragmaPrefix_leading` identifies that prefix with the scanner's leading trivia
on successful reads. A later trivia error preserves earlier directives.

A reference with `no-default-lib="true"` contributes no file. Otherwise the first
present attribute in the order `types`, `lib`, `path` supplies the file name.
An invalid resolution mode reports TS1453 on the type name. A malformed reference
reports TS1084 over the comment. Reassigning a nonempty AMD module name reports
TS2458 on the new comment, which supplies the next name even when empty.
The compiler appends these diagnostics after parser errors, by first occurrence
of the directive kind and then by source order within that kind. Run
`make ts-tree-probes` to compare byte ranges, names, flags and diagnostic order
for TS, TSX and declaration files.

The compiler probes in `tools/typescript/probe_context.mjs` exercise
function signatures, arrow bodies, class members, conditional expressions
and JSX containers. Use `await(x)` and `yield(x)` to distinguish a call
from an operator. Even a plain function can parse `await x` as an operator.
Type entry clears both flags. JSX containers inherit the restriction on
`in` from a loop initializer. Parenthesizing the inner expression allows
`in` there. A static block parses `await(1)` and `return;` with later
diagnostics TS18037 and TS18041 respectively.

In `crates/seedbed_typescript/grammar/`, `sources.tsv` independently maps compiler functions
to these IDs. Register explicit alternative names and the translated function in
`Proofs.TypeScript.implementations`. Run `make ts-generate` to update `manifest.tsv`,
`results.tsv`, `implementations.tsv` and `theorems.txt`. The grammar check inspects tracked Rust sources
and Lean checks that the function is defined in `SeedbedTypeScript.Funs`. Only register
a whole rule in `Proofs.TypeScript.Obligations` once the proof covers all its alternatives.
Use a helper entry for a theorem outside the grammar. When registering that theorem
for a rule, keep its fully qualified name, defining module and witness. Keep each alternative in
`pending_spec.txt`, `pending_functions.txt` and `pending_proofs.txt` until the corresponding
body, implementation and typed proof are present. The comparison with HEAD detects dropped
alternatives, removed modes, lost source mappings and previously completed work reopened as pending.

The parser stages in `manifest.tsv` are `initial` for the first verified
grammar, `full` for a body in the expanding specification, and `shared`
when both grammars define the same alternative. A shared row separates
the initial and full edge lists with `|`, in that order. Each grammar
must resolve its own calls in every supported dialect. Adding a body to
one grammar preserves the other's coverage. The `ts-ast` fixture suite
selects the initial grammar, including shared alternatives. `ProofScope.initial`
uses the alternative labels from `Initial.grammar` for the parser theorems.
On a shared row, keep the original ID for the initial parser. Track the
full parser separately as `full/<id>` in `pending_functions.txt` and
`pending_proofs.txt`. A full-only row uses its plain ID. The specification
and compiler source lists always use plain IDs.

The full grammar has 623 alternatives across 249 rules. Rust has 59 direct
rules and 190 recursive entries. Both pending lists are
empty. The public file entry points
`parse` and `parse_checked` still use the initial grammar.

`make ts-generate` writes `src/parser/rule.rs` from the full grammar and
its result kinds. `RecursiveObligations` derives the remaining rules and
their exact labels from that same grammar. The generator writes their
Rust wrappers in `src/parser/recursive.rs`, the proofs in
`Parser/DriverEntries.lean` and their witnesses in `RecursiveCoverage.lean`.
Keep all three in sync with the ledgers and the TypeScript translation.
`Coverage.lean` checks the entry point, rule, labels and theorem statement
for every recursive wrapper. For example, `file.elements` and
`full/file.elements` require separate proofs. The two bodies of `type`
have disjoint labels and keep plain IDs.

`seedbed_typescript.parser.rule.decode_exact` checks that
each full grammar body has exactly one translated Rust rule ID of its
declared result kind. `Spec.TypeScript.Full.Stage` selects a closed subset
for direct Rust calls. Extend `available` only when all calls in the rule,
including probes, are implemented. Keep the full grammar unchanged when
expanding this subset.

`full::parse_rule` takes the source, a `full::Parser`, a request and a rule.
Depth zero reports exhaustion. At positive depth, an unavailable rule
returns `StageError::Pending` with its exact ID. Only a miss can select
another alternative or become an absent optional value. Negative lookahead
restores the live token prefix even on success.

`full::probe_incremental` combines the direct stage with `Full.driverRules`.
`Full.driver_grammar` proves that this combination is the full grammar.
`probe_complete_spec` relates the translated Rust call to the Lean evaluator
and excludes `StageError::Pending`. Use a valid token log, matching dialect,
a context satisfying `EntryContext` and a machine with `U32.max < Usize.max`.
A nested JSX entry may need a link to the enclosing tag in the arena.
Depth exhaustion and capacity failures remain explicit. `callable_exact`
gives the unique Rust rule ID for each grammar entry.

`full::recursive::parse_file` reads raw elements. A closing brace can end
the list. `Full.readSourceFile` handles UTF-8 validation, file-level retries
and EOF. `Full.parseFile` also checks pragmas. `Full.parseChecked` adds the
later syntax checks.

In a type probe, a missing initializer before a comma or closing delimiter
can succeed with a zero-width identifier immediately after the equals sign.

Binary levels and comma expressions reuse the same depth for each operand.
The comma loop can finish with yield operands. Multiplication, addition and
shifts call the power rule. Relational operators feed equality, bitwise,
logical and conditional expressions. A disallowed `in` stays unread, even
when escaped. A selected escaped `in` or `instanceof` fails at its start.
The same-line `as` and `satisfies` suffixes call the type rule.
In a conditional, only the true branch restores `in` and clears
the decorator flag.
Both branches can finish with generator yields. Template substitutions
use the expression entry or the type entry according to the enclosing rule.
Tagged substitutions use their own continuation goal. Each additional span
reuses the depth of the first span.

The power rule reads its right operand recursively. In `x ** -y` the minus
is valid. In `-x ** y` the error points to the minus. The first token decides
whether a power is allowed even when the operand parses as an identifier.
A prefix update calls the left-hand side directly. A postfix update stops
at a line break. Await always peeks at the next token, even in an async body.

The angle assertion entry misses in TSX before scanning. In TS, an opening
angle calls the type rule. For JSX after a unary operator, the first angle
is enough to try a fragment. At an ordinary update entry, look for a name
or a closing angle first.

An omitted array element ends where it starts, before the comma's trivia.
Its separate cursor advances past the comma. An argument allows `in`,
clears the decorator flag and cannot be an elision. The array list calls
the element rule at the closing bracket. A miss there ends the list.
Keep the direct comparisons with the complete Lean tree and the Rust tests
for closing brackets and trailing commas.

The primary expression reader tries a meta property before a constructor
on `new`. Constructor lookahead leaves the dot for `new.target`. After a
valid constructor lead, a missing member reports the end of `new`. A
following `?.` reports its own start. Keep absent arguments distinct
from an empty list in the arena and in the projected tree.
Parentheses preserve their own tree node and enable `in` in the expression.

Member expressions and left-hand sides share a loop over properties,
bracketed indices, tagged templates, same-line non-null assertions and
type argument probes. Only the left-hand side consumes calls and tries
an optional chain. In `new C.x(yield).p`, the constructor owns the arguments
and the outer left-hand side owns `.p`. The member loop reuses its depth
for every suffix.

An element access returns the inner expression with a separate cursor
after `]`. A computed property name includes the brackets in its span.
Both enable `in` in the expression. In a decorator, leave `[` for the
enclosing production. A type argument list reads its opening angle with
the type delimiter goal. In a type probe, each comma hole advances to the
next item before calling the type argument rule. The expression
site turns a lexical error into a miss and preserves depth exhaustion.

Property lists and argument lists share one comma loop. A property list
checks for `@` before every child, including the first. An argument list
returns the outer parenthesis range and the inner item range separately.
Spreads create `SpreadAssignment` in objects and `SpreadElement` in calls
and arrays. In generators, `{...yield}` and `(yield, ...yield)` exercise
successful lists. Empty and trailing lists still reach the getter or arrow
rule at the closing delimiter.

For an object binding, try a shorthand name after the optional spread.
If a colon follows, restore the token prefix and read the property key
from the start of the name. The colon commits the binding target. A
computed key calls the expression rule inside its brackets. Probe both
the property and the enclosing pattern to check the committed token prefix.

The driver loops over a stack of saved continuations. Every child spends one
depth unit. A sibling reuses the same depth and the same slot. The proof of
`Delivers.call` works with any valid stack suffix and bounds the slot count by
the initial depth. `Delivers.doc` saves the reader entry when parsing a
JSDoc parameter type. Nested reads retain the outer entry. On success
the outermost reader restores prefix stars in the physical token trace.
`probe_full_fuel` relates a result other than depth exhaustion to the
grammar's full fuel bound for an offset at or before EOF.

The driver scans the first token of a rule once, under the normal goal, and passes it in
`Input::ahead`. `known_scan` returns a copy when the position, goal and mode match and scans
again otherwise. A frame resumes with the token it started with. `driver/tokens.rs` keeps 64
such tokens by position. In Lean, `Input.Fresh` says that the token is what the scanner returns
there. Theorems that scan take `[src.Fresh]`, and an input without a token always has it.
`Input` needs a separate lifetime for each borrow: with one shared lifetime Aeneas fails on
loops that pass the input on.

The direct rule probes in `make ts-tree-probes` compare Rust with Lean and
the compiler for bindings, references, labels, dotted property names,
private names, literals, `this`, `super`, `import` and meta properties.
For a regex the scanner starts again before leading trivia with the regex
goal. Only the second read enters the token trace. The `import` head peeks
at the following delimiter before committing. A `super` expression commits
the keyword even if the delimiter is missing. In a meta property the dot
commits the required name. A hash name there produces an Identifier node
and keeps its PrivateIdentifier token.

The direct punctuation probes run in TS, TSX and declaration files.
The same semicolon produces an EmptyStatement at file scope and a
SemicolonClassElement in a class. A rest binding and a rest parameter
each commit a DotDotDotToken. A definite assignment assertion requires
the exclamation mark to be on the same line, including through comments.
The type delimiter goal takes only the star from `*=v` in a type.
The normal goal consumes both bytes for the assignment operator.
Lean's `assignmentEntries` supplies all 16 assignment spellings.

For `module_export_name`, only a missed name permits a quoted string.
The `namespace_segment` rule commits the dot and requires a name. The
returned name excludes the dot, while the trace contains both tokens.
The single arrow parameter wraps an identifier in the enclosing context.
After a dot, a property starting on a new line needs another lookahead.
If another property name follows on that line, `property_access` misses
and leaves both tokens untouched. This includes private names.

The primitive type reader leaves a dotted name like `number.X` for a type
reference. It checks for the dot before validating keyword escapes.
`void` and `this` need no lookahead. An async arrow head checks the escape
before looking for a line break. A speculative type probe defers the escape
error. The committed scan still keeps both escape flags.

The `literal_type` reader wraps the literal in a LiteralType node. A minus
commits only when the next nontrivia bytes start a number. The intervening
PrefixUnaryExpression spans the minus and operand. The operand keeps its
own span. A template with no substitutions retains its raw text, cooked
UTF-16 and escape flags, including deferred escape errors.

After a star, a missing `as` lets a namespace export fall back to a bare
star export. A namespace import requires `as` there. The import name is an
identifier reference. An export also accepts quoted names, private names
and reserved words. Both rules record the star, keyword and name in order.

The mapped type rules `readonly_modifier` and `optional_modifier` return
`full::Value::At(node, stop)`. In `-readonly` and `+?` the sign is the
entire node, while the cursor advances past both tokens. A missing second
token is a syntax error. The unsigned forms consume one token.

For `jsdoc_namepath_type`, the first scan checks the `module` keyword.
Only the rescan under the `jsdocNamepath` goal enters the trace.
An extended namepath requires an immediate token boundary. Leading trivia
on the next token or a lexical error there fails this check at the path end.

The `modifier` reader commits only the keyword. Lookahead checks the next
tokens before validating escapes. For example, `export default async function`
allows a line break after `default` and forbids one between `async` and
`function`. The two context flags distinguish `const enum` from a type
parameter modifier and keep a static block available to the class parser.

The `qualified_name` rule reads a dot and the right side of a type name.
A single `<` leaves the dot for the type arguments in `A.<T>`. A type probe
can return a zero-width missing identifier at the end of the dot. It can
also keep a private name that ordinary type parsing rejects at its end.

JSX fragments use the entry context for the opening angle and the child
goal for the closing `</`. Both read `>` under the tag goal. An opening
angle can start an element instead, so a missing `>` commits only after
`</`. In a JSX name the colon is ordinary punctuation. It requires a
second tag identifier. With no colon, `jsx_attribute_name` retries the
simple identifier and records only that token. Both parts of a namespaced
name and plain attributes treat `this` as an identifier.

The `jsx_tag_name` rule tries a namespaced name and a dotted name before
accepting a bare name. In `this.A.this` only the first word is a
`ThisKeyword`. The two property names use the ordinary scanner goal.
Each dot commits to another public property. The member loop folds left
and reuses the same child depth. Its proof bounds the number of remaining
steps by the remaining byte count. The `jsx_closing_element` reader takes
`</` under the child goal and one final `>` under the tag goal.

The `break_statement` and `continue_statement` readers try a label only
when the next token cannot end the statement. A line break inside a block
comment can end it. The `debugger_statement` reader goes straight to the
terminator. All three share the terminator check with `export as namespace`
declarations. The latter can miss until `export as` matches. Only after the
three keywords match does the reader add them to the trace.
Direct error probes compare the kind and UTF-8 byte offset with Lean and
check the specified parse diagnostic against the compiler.

The `entity_name` reader folds qualified names from the left. In `A.B.<T>`
the tree ends after `B` and the cursor advances past the second dot. This
rule uses `full::Value::At` so both byte positions survive dispatch.

Import and export specifiers try the type-only alias, value alias,
type-only name and plain name in that order. In `type as X` the original
name is `type`. In `type as as Y` the original name is `as` and the specifier is
type-only. Each miss restores the live token prefix. The import reader
checks the local binding after choosing a form. An export can use a
quoted target where an import would report a syntax error.

Named imports and exports store a `full::Items` list of node IDs. The list
starts just after the opening brace and stops before trivia on the closing
brace. A trailing comma belongs to the list. The outer node includes both
braces. Every entry uses the same depth budget. A `from` followed by a
string ends the list before either token is consumed.

The import clause stores an ordinary, type-only or deferred phase and
separate optional children for the default name and named bindings.
In `import type from 'm'` the default name is `type`. A second `from` in
`import type from from 'm'` makes the first one a type-only default name.
For import-equals cases the compiler exposes only the binding and phase.
The direct probes compare those fields and use a matching `from`
declaration to check the standalone clause tree and trace.

The `modifier_list` reader returns `full::Value::Items` with at least one
modifier. Its span starts before leading trivia and ends on the last keyword.
Each modifier uses the same child depth. A second `static` stays available
as a member name. In class modifier context the reader also stops before a
static block. Direct probes compare each group between decorators with the
compiler's modifier array, including token flags and the list's byte range.

`make ts-tree-probes` also compares the 17 file operations in both modes and
the whole-file witnesses in `crates/seedbed_typescript/resources/full/`.
Each row of `full/cases.tsv` names a committed alternative and its UTF-8 byte
range. One file can witness many alternatives. The 348 files cover 587 TS and
620 TSX pairs, including 24 zero-width matches. A separate TSX probe compares
the direct self-closing entry with the selected opening tag in `<C<T>/>`.
The 65 initial pairs remain covered by `make ts-ast`.

After building the TypeScript probe dependencies, use
`ONLY=jsx node tools/typescript/compare_witnesses.mjs` to select a group,
rule or numbered case. To propose a new set of files, run
`node tools/typescript/gen_witnesses.mjs target/new-full` with a fresh output
directory. It uses compiler-accepted inputs from the comparison examples,
collects marks from Lean's final file pass and favors inputs covering the most
remaining pairs. Review changes to sources and ranges together before replacing
the committed suite. The regular comparison always reads the committed files.

`Spec.TypeScript.Initial.resultKind` assigns a result to each rule. Its
`denote` function determines the return type of `Grammar.body Value r`.
Use `action` to build a result from the typed children of an alternative.
The file rule returns a statement list. The file entry point adds EOF
and constructs the source file. Delimited lists retain both the outer
and inner spans. Lexical rules and later checks have separate entry
points and cannot return a parser value.

The `access` result describes one operation on an expression. An
`AccessStep` pairs that operation with its exclusive end. The `chain`
result keeps a `?.` node, a required first step and a list of implicit
continuations. The ordinary and constructor suffixes use the same
step type. An empty chain cannot be constructed.

`make ts-grammar` checks the result of every rule against the phase of
each completed alternative. `make ts-ast` checks each projected rule
result against `results.tsv` before comparing it with Rust. For a chain
of suffixes the result belongs to the entire invocation.

`Initial.Graph.describe` collects typed edges from each grammar body.
`peek` returns the scanned token, including EOF and its leading trivia,
without advancing the cursor or adding to the trace. It propagates lexical
errors. Use `look` for positive lookahead and `negative` for its complement.
Both discard any consumed tokens and marks. During speculation, a lexical
or syntax error acts as a miss. Pending rules, exhausted depth and lack of
progress propagate through both operators and through `attempt`.

`Spec.TypeScript.Combinators` proves the shared evaluator laws used by
the Rust bridge. `ReplayEval` proves that replay of a speculative parse
at the same position and context recovers the raw reply, including the
original diagnostic. A larger depth gives that same reply when the
first probe did not exhaust its budget. The initial type argument rule
uses negative lookahead to exclude reserved reference names.

`Repeated` records each advancing step and the final miss. A run with
`n` items consumes at least `n` bytes. `Form.foldLeft` combines these items
with a required head in source order. `Form.separated1` keeps each paired
separator and the optional trailing separator. `Form.commaItems` records
the list's inner byte range and controls empty lists and trailing commas
independently. `Form.delimited` commits after the opener. Wrap it in
`attempt` when a failed list should allow another parse.

`Form.through done item` consumes a nonempty sequence through the first
item satisfying `done`. It never probes past that item. An earlier miss
propagates, so use `cut` on the item to require a terminator after a
committed opener. `Through.last_done` identifies the final item and
`Through.segment` proves that the concatenated token trace covers the
consumed bytes. `gatherThroughRequests_hit` counts exactly one step per
item. The scanner cost of each step is tracked separately.

`Form.suffix` parses the head once. A predicate on the context and head
decides whether to try the tail. Skipping it costs no scanner requests.
Skipping and an ordinary miss both preserve the head's cursor and trace.
Other failures propagate. The grammar graph marks only the tail's edges
with `suffix`. See `Spec.TypeScript.Suffix` for the evaluator laws.

`Form.validate` checks a successfully parsed value in its context.
Returning `some p` reports a syntax error at byte `p`. Returning `none`
preserves the value, cursor and trace. Validation adds no scanner calls.
An ordinary choice propagates the error. A surrounding `attempt` allows
another alternative. Use `guard` when a failed condition means a miss.

`Initial.Cost.fileRequests` models scanner requests for one evaluation
of `runFile`, including probes, retries, the last failed repetition and
the EOF check. It uses the evaluator's replies to select the same branches.
The count excludes the work of computing the measurement itself. See
`CostExamples.lean` for direct runs at depth 64. In the initial TSX grammar,
`x;` makes 21 requests and commits three tokens including EOF.
`f<A<B>>(x);` makes 45 and commits twelve.

`Cost.fileRequests_bound` gives a conservative upper bound of
`factor ^ depth + 1`. The factor is at least one. It bounds every rule's
width by counting terminals and references on both branches of a choice
and allowing one more repetition attempt than the source length in bytes.
It doubles the resulting width to cover JSDoc parameter types. Each
terminal there can make one extra request for a leading asterisk.
Measure ambiguous prefixes separately as the grammar grows.

`Graph.closed g keep` checks that each selected rule has a body with
distinct labels and every call stays in the selection. This includes calls
inside lookahead, optional branches and retries. `Graph.run_congr` proves
that changing the remaining bodies preserves each selected rule's full
reply at every depth. `GraphSlice.lean` checks the initial parser and
proves that direct runs of its type grammar agree with that parser.

`Spec.TypeScript.Full.Tree` defines the growing full grammar's node kinds.
Each `Kind.layout` determines the types and order of its fields. A required
child, an optional child, a list and an optional list are distinct. Store
the list's inner byte range and trailing comma even when it contains holes.
`Fields.child_lt` proves that every visited child is smaller than the fields
that contain it, independently of the node kind.

`Form.mapWithContext` passes the current scope to a tree action without
changing the trace. `Node.inContext` stores the seven parser flags from
`Flags.ofContext`. The `with` body sets `inWithStatement` even for nested
functions. The operand of `with` keeps the enclosing scope. Optional
chains have a separate flag and identifier escapes follow the source.

`make ts-tree-probes` exports the layouts and 31 hand-built Lean trees
to compare with the compiler. Check raw field keys as well as child order
from `forEachChild`. Test mutations of both nodes and lists. These samples
exercise the tree schema before the full grammar can parse the files.

`Node.functionType` and `Node.constructorType` preserve the difference
between an absent type parameter list and an empty `<>`. Both require
a parameter list and a return type. The `abstract` token of a constructor
is the single child in its modifier list. The list starts before leading
trivia and the token starts after it. The `new` keyword has no child.
Neither node carries type arguments.

The tree for `f<T>` has an `ExpressionWithTypeArguments` wrapper.
`Node.callTarget` moves the type list to an immediately following call,
tag or constructor. An explicit `?.` keeps the inner wrapper, so the
call in `f<T>?.(x)` has no type list of its own. In `f?.<T>(x)` the
call owns the list and the question dot precedes it in child order.
`Suffix.instantiation_eq_iff` recovers the base, type list, ending byte
and flags from a standalone instantiation.

Template fragments retain their complete spelling, the raw body without
delimiters, the cooked UTF-16 units and the four template flag bits.
`replayTemplateLiteral_of_scan` proves that replay of the exact span
recovers the same fragment for tagged and untagged scans. A braced
Unicode escape adds the field `hasExtendedUnicodeEscape` with value
`true`. Otherwise the field is absent. The tree probes check the own
keys and rescan each fragment in its enclosing template's lexical goal.

`Full.templateExpression` reads an ordinary template under `templateStart`.
Each substitution permits `in` and comma expressions. The following
`templateContinuation` starts before any trivia on the closing brace.
The brace belongs to the fragment. `templateExpression_hit` proves that
the committed tree and trace of a substituted template contain a head,
one expression for each middle and exactly one final expression and tail.
Nested templates finish their own tails before the outer scan resumes.

`Full.templateLiteralType` uses the same scanner goals for a head and
its continuations. Each substitution calls the type grammar.
`templateLiteralType_hit` proves that every type is followed by a
middle or a tail and that the tail ends the list. A type with no
substitution uses `literal_type.template` and keeps the ordinary
scanner's deferred escape errors. The tree probes exercise nested
templates, mapped key remapping and conditional types with `infer`.

`Full.taggedTemplate` starts with the normal scanner and resumes with
`taggedTemplateContinuation`. `taggedTemplate_hit` proves the same pairing
of expressions and fragments under those goals. Invalid escapes survive
in the tagged fragments. An untagged template inside a substitution
still reports its own escape errors. A tag can follow a line break,
another template, a call or a type argument list.

`Full.typeRule` clears the enclosing await and yield flags. The eleven
primitive keywords produce leaves. Ten of them defer to a
qualified name when a dot follows, even across trivia. That decision
precedes TS1260 for escaped syntax keywords. `void` always stays a
keyword. `this` produces a `ThisType` leaf. Each literal type contains
one child. For `-1n` that child is a prefix expression with a BigInt
operand. Template literal types without substitutions keep invalid escapes.
The type probes check complete subtrees, token traces and marks inside
ordinary declarations, loops and async generators.

`Full.functionType` accepts a leading type parameter list or a
parenthesized signature. After `(`, either `)` or `...` commits to a
signature. After `this` or a binding name, the deciding tokens are
`:`, `,`, `?`, `=` or a closing parenthesis followed by `=>`.
A line break before the arrow is allowed. The lookahead parses a
binding pattern speculatively. In `([T?])` it fails and leaves the
grouped tuple type intact. In `([x]) => T` only the committed parse
contributes a binding pattern to the trace.
In `f<<T>(x:T)=>T>(g)` the type argument list opens under the type
delimiter goal and the inner type parameter list opens under the
normal goal. The compiler can omit the first `<` in its children.
Check the full `<<` spelling and require both tokens in the trace.

`Full.constructorType` recognizes `new` and `abstract new` before the
conditional type grammar. The two words may cross a line break.
The lookahead checks for `new` before enforcing the spelling of
`abstract`. An escaped `abstract` can still name a type.
The parameter list uses an ordinary function context. The return
type after `=>` permits a predicate or a nested conditional even
when the constructor appears in the bound of another conditional.

`run_keyword_type` reduces the eleven alternatives to one token lookup
and at most one following scan. Outside diagnostic lookahead,
`keywordType_hit` requires a plain spelling. `keywordType_dotted` proves that every token except
`void` misses this rule before a dot. `run_literalType_negative`
identifies the signed literal's two tokens and exact child, or the
miss or lexical error after the minus. `parenthesizedType_hit` gives
both directions of the grouping rule, including the inner trace.

`Full.postfixType` folds same-line brackets, `!` and `?` over a primary type.
`A[][T]` indexes the array and `A[T][]` forms an array of the indexed
type. A line break before `[` ends the type. Line breaks inside the
brackets are allowed. The index guard recognizes a type start, including
a signed literal or a nested parenthesized type. In `A[-x]` and `A[(+1)]`
the array rule expects a closing bracket at the first interior token.
`indexTypeStart_hit` proves that the guard consumes no input or tokens.
`postfixType_order` and `TypeSuffix.spans` give the increasing ends
of all intermediate nodes. During diagnostic lookahead a missing `]`
can be inserted before the next token, including a conditional separator.
The strict rule always requires the real closing bracket.

In `T![]?` the array contains a non-nullable type and the array itself
is nullable. Both JSDoc nodes have `postfix` set to true. A single `?`
stays available for a conditional when a type can follow. In
`x as T? -1 : y` the expression branches on `x as T`. In `x as T? - y`
the subtraction follows an assertion to `T?`. Neither `??` nor `!=`
splits at a type suffix.

For JSDoc type nodes the compiler's `getStart` stops at a leading
comment. In `/*🍐*/ T![]` that places the child `T!` before its parent
array. The full tree projection uses `skipTrivia` at the JSDoc node's
`pos` to find the first syntax byte. For a suffix this must equal the
operand's start. Marks and token trivia still cover the comment.

`Full.jsdocAllType` consumes the star in `let x:*=1`. A prefix question
mark also uses the type delimiter goal. In `??T` each `?` starts a
separate nullable type. The combined assignment token `??=` stays intact.
Before a comma, closing brace, closing parenthesis, closing angle,
equals sign or single bar, `?` produces a `JSDocUnknownType` leaf.
Otherwise it takes a complete type as its operand. A prefix `!` takes
only a primary type, so `?T[]` wraps the array and `!T[]` wraps its
element. In this position `keyof`, `readonly`, `unique`, `infer` and
`new` can start ordinary references. Both prefix wrappers have
`postfix` set to false.

`Full.jsdocFunctionType` selects a signature when the token after
`function` is an opening parenthesis, even across a line break.
Otherwise the word forms a type reference on its own. In that case
the parser leaves a following dot or argument list untouched.
The signature can end after the closing parenthesis or continue
with a colon and a return type or predicate.

`Full.jsdocParameters` clears the yield and await flags for the list.
Each parameter holds a type or type predicate. In `function(...T=)`
the optional wrapper contains the variadic wrapper around `T`.
The parameter's rest token, question token and initializer stay absent.
In `function(this:T, new:U, V)` the first two names are identifiers,
and the last parameter contains only the type `V`.

`Full.firstJSDocIssue` checks the parsed tree in preorder.
In ordinary TypeScript a JSDoc-only type gets TS8020. A dot before
type reference arguments in `F.<T>` gets the same code at the dot.
A prefix `?` or `!` gets TS17020 and a postfix one gets TS17019.
The optional tuple member in `[number?]` is legal. The tree comparison
checks the first such diagnostic after parsing. Unresolved names
have no effect on this check.

`make ts-tree-probes` requires a matching tree, token trace and derivation
in both TS and TSX for all 24 regular type node kinds and eight JSDoc
type node kinds reachable in source files. A type operator can take
`new` as a reference name in `keyof new`. A standalone `new` in type
position starts a constructor signature.

`tools/typescript/type_callers.mjs` records 67 uses of eight type entry
points in 47 compiler parser functions. Each row gives the caller, a
Lean witness in `sources.tsv` and the uses in source order. Parentheses
mark a direct call. A bare name is passed as a callback. A batch number
marks a caller awaiting its full grammar body. Only the JSDoc comment
parser's augmentation helper is excluded. `make ts-grammar` checks the
calls against the pinned compiler and the witnesses against the manifest.

`Full.declaration` recognizes type aliases, interfaces, enums, modules, static
imports and exports. Bare `type`
and `interface` require a name on the same line. `declaration_rollback`
proves that a failed prefix leaves the cursor, token list and marks
unchanged. After `declare type` the declaration has already committed.
A line break before its name gets TS1142. A `declare` modifier sets the
ambient flag on the declaration, its contents and each modifier root.

`type X = intrinsic` has an `IntrinsicKeyword` body. In `type X = intrinsic.T`
and `let x: intrinsic` the name belongs to a type reference. An interface
stores its members directly. The shared heritage rules reuse an existing
expression with type arguments in `extends A<T>, B`. Immediately before
the opening brace in `extends A<T> {}`, the expression stops at `A` and
the heritage rule reads the type arguments. The compiler comparison
checks the different goals at the closing angle. It also checks that
`interface I implements A {}` parses before getting TS1176.

`Full.enumMembers` clears the yield and await contexts while reading
the list between braces. The enum name retains its outer context.
`enumMember_hit` proves that an initializer permits `in`. A trailing
comma belongs to the member list. The parser preserves private names.
The compiler reports TS18024 on the name in a later pass.
`Full.Node.privateEnumNames` collects those name spans in preorder,
including members of enums inside nested module blocks.

`namespacePart_chain` describes each nested declaration in `namespace A.B.C {}`.
The nested declarations start at `B` and `C` and end at the same closing
brace. Only the outer declaration takes modifiers. The `Namespace` flag
follows the keyword throughout the chain. Quoted modules and global
augmentations can end at a terminator. Named modules require braces.

Ordinary blocks and module blocks share `Full.statementList`. It currently
accepts empty statements, nested blocks, declarations and expression
statements. Only ordinary blocks record a line break after the opening
brace. The compiler comparison checks nested declaration marks, list
bounds and automatic semicolons in TS, TSX and declaration files.

`Full.importPhase` reads an ordinary, type-only or deferred clause.
`import type from 'm'` binds the name `type`. In `import type from from 'm'`
the name is `from`. Within braces, `type as X` renames a value while
`type as as X` renames a type. `clausePart_hit` and `specifierParts_mark`
relate these decisions to the imported names and derivation.
Keep `import defer 'm'` distinct in the trace even though the tree has no clause.
`import('m')` and `import.meta` remain expressions.
Before a single `<`, an internal import-equals reference consumes a final
dot without extending the name. The dot in `import A = B.` belongs to the
declaration if the next line starts with `<T>x` in TS or `<T/>` in TSX.

`Full.exportValue` and `Full.exportPart` enable await while parsing the
children and restore the original context on the parent. A default interface
has export and default modifiers. A default expression has an `ExportAssignment`
node whose `isExportEquals` field is `undefined`. Only `export = value` sets it to true.

Static module attributes include the keyword in their range. The compiler
fields `assertClause` and `attributes` refer to the same node. Traverse it once.
The `with` clause on an import may follow a line break. An import's `assert`
and both spellings on a re-export must start on the same line as the preceding
token. `Node.reExport_attributes` requires a module specifier whenever a
re-export carries attributes. The comparison in `tools/typescript/module_marks.mjs`
checks the committed alternatives and byte ranges of these forms.

`Full.typeOperator` nests `keyof`, `unique` and `readonly` from right to left.
In `keyof T[K][] & C` both brackets belong to the operand of `keyof`.
In `(keyof T)[K]` the index applies to the whole parenthesized type.
`typeOperator_foldr` proves that each prefix consumes one level of depth
and wraps the result of the remaining operators in source order.
`typePrefix_hit` requires a plain spelling in the strict grammar.
In `f<keyof .X<T>[]>(x)`, diagnostic lookahead can supply a missing name
before the dot, then read the nested arguments and the array brackets.
Strict replay reports TS1110 at the dot. `missingTypeName_strict` proves
that a missing name can never enter a successful ordinary parse this way.

`Full.typeSeries` groups intersections more tightly than unions.
Each level produces one flat list. A leading separator creates a
list even for one member. `TypeSeries.build_singleton` proves that
the result equals its first member exactly when no separator occurred.
The list starts before leading trivia. The node starts at the first
separator or the first member. The `leading` mark includes the first
member in place of a `first` mark. Each `more` mark starts before the
next separator's trivia and includes the following member.

After a leading or repeated separator, `Full.ungroupedCallable`
parses a function or constructor type before reporting TS1385–1388.
Errors inside the signature take precedence. In `A | /* */ () => T`
the error starts at byte 3, before the comment. In `A | () => ;`
the missing result is the first error, at the semicolon.
Parentheses around the entire signature allow `A | (() => T)`.
Diagnostic lookahead keeps the bare signature long enough to decide
whether to commit to type arguments in an expression.

In `f<A |>(x)` the type argument probe can insert a missing member
at the closing angle. The strict replay reports TS1110 there.
`missingConstituent_strict` excludes this insertion outside the probe.
In `f<A | B>+x` the plus vetoes the type arguments. The ordinary
expression keeps the bitwise operator. A doubled `||` or `&&` stays
one token in either context.

`Full.conditionalType` takes `extends` only on the same line as the
preceding union. Its bound disallows another conditional at that level.
Parentheses, type arguments and indices inside the bound re-enable
conditionals, as do both branches. In `A extends keyof B | C ? X : Y`
only the union and `keyof` nodes carry the restricted context flag.
The `extends` mark starts at the end of the check type and includes
both branches. In `A extends B ? C : D extends E ? F : G` the false
branch contains the second conditional.

`Full.inferType` binds one name. In `infer U extends A ? X : Y` the
question mark makes the constraint probe rewind. The conditional then
takes `extends A`. In `T extends infer U extends A ? U : never` the
restricted context keeps the constraint on `U`. The `InferType`, its
`TypeParameter` and the name carry that context. The parameter mark
ends just after the name. The separate constraint mark includes the
second `extends` and its type. A line break before `extends` permits
an inference constraint but prevents a conditional.

After a line break, the inference probe tries the bound with diagnostic
recovery enabled. When a question mark follows that bound, the probe
discards the constraint, including any diagnostics. For example, in
`let x:infer U\nextends B. ? Y : N` the type stops at `U`. The compiler
reports TS1128 at `extends`. Without `? Y : N` the strict parse reports a
missing name after the dot. `inferConstraint_rollback` restores the byte
offset and the empty trace. The probe cannot enter itself recursively.

`Full.tupleType` preserves an empty list in `[]` and the final comma in `[T?, ...U?,]`.
The first element becomes an `OptionalType`. The second is a `RestType` with
a nullable child. Only an outer postfix nullable node becomes optional.
`postfix_type.nullable` consumes the question mark. The zero-width
`optional_type.question` records the conversion at the end of the element.
`tupleItem_single` proves that a strict parse requires a comma between
elements. The diagnostic probe can advance over a missing comma in
`f<[T U]>(x)` so that strict replay reports TS1005 at `U`.

The tuple label probe looks through optional dots, one identifier or
keyword and an optional question mark to the colon. The surrounding
list tests the first token as a type start. This admits `[...if:T]` and
rejects `[if:T]`. In `[...x?: T?]` the dots and first question mark are
children of the named member. Only the second question mark belongs to
the type. The parser preserves misplaced markers for later checks.

In an ordinary type, `this is T` requires `is` on the same line as `this`.
The assertion form requires a name or `this` on the same line as `asserts`.
The optional `is T` can start on the next line, even in `asserts this\nis T`.
`asserts` alone and `asserts<T>` remain type references.
`assertsAhead_hit` characterizes the two-token lookahead and its empty trace.
The type grammar records these predicates wherever they parse. A later check
can restrict their placement.

`Full.typeOrPredicate` tests an identifier followed by a same-line `is`
before parsing a general type. In a return annotation, `asserts is T` has
the parameter name `asserts` and no assertion modifier. A nested function
inside an async generator retains the outer yield and await flags on the
named predicate and its parameter. Its target type clears both flags.
`typeOrPredicate_result` proves that a failed guard parses a general type
at the original byte, while a matched guard commits to the predicate.

`Full.signatureReturn` includes the arrow or colon in its mark. Its result
node starts after the delimiter and any leading trivia. `returnAfter` lets
each caller require its own delimiter. Both forms enable conditional types
without clearing yield or await before the predicate test. In
`A extends () => T extends U ? X : Y ? B : C` the return type consumes
the first pair of branches and leaves the second pair to the outer type.

`Full.thisParameter` builds an `Identifier` from the `kwThis` token.
Both fixed and braced escapes can spell this name. The parameter and its
name inherit the function's yield and await flags. `Full.annotation`
includes the colon in its mark and calls the type grammar directly.
The type clears both flags and checks its own syntax keywords for escapes.
In `function f(thi\u0073: thi\u0073);` only the second escape gets TS1260.

The compiler uses the same `Parameter` shape for ordinary parameters
and JSDoc-style function types. Only a JSDoc function type can omit
the name. `Node.parameter` and `Node.thisParameter` always supply one,
and `applyParameterModifiers` preserves it. The tree comparison rejects
an absent name under any other parent.

`Full.typeOperandBoundary` includes the initializer's `=` and the signature's
`=>`. During type argument lookahead an omitted annotation target leaves
these tokens available to their callers. The same applies inside a union,
type operator, predicate, function result or conditional branch.
In `f<(x:=1)=>T>(x)` the probe reads the initializer and the arrow, then
strict replay reports TS1110 at the equals sign. `annotationTarget_probe`
proves that the missing type has zero width and contributes no trace.
`annotationTarget_strict` reduces the ordinary target to the type rule.

`Full.parameter` reads any modifiers and decorators in source order before
trying the `this` parameter. The node starts at the first decorator or
modifier when present. Its modifier list starts before leading trivia.
In `@d export @e readonly x` all four entries belong to that list.
A second `static` ends the list even across a decorator group. For example,
the final `static` names the parameter in `static export @d readonly static`.
`modifierGroups_hit` records the full list span and proves the list is
nonempty. Its `GroupOrder` witness bounds each entry within the list,
keeps successive spans disjoint and limits the whole list to one `static`.
A modified `this` reports TS1433 at the start of the list after parsing its
annotation. In `function f(@d this:);` the missing type gets TS1110 first.

The ordinary binding mark includes any rest token and ends at the name
or binding pattern.
The optional marker, annotation and default have separate marks.
`...x?: T[] = a` parses with all five children. Later checks decide
whether the combination is legal. When an initializer is missing,
the error points past trivia at the next token, as in `x = /* */ )`.

During type argument lookahead an initializer can have a missing expression
before a comma or closing `)`, `]` or `}`. The inserted identifier has
zero width just after `=`. A greater-than token can belong to a comparison
inside the initializer, so it stays with the expression parser.
In `f<new ([x=])=>T>(x)` the constructor already requires parameters and
strict replay reports TS1109 at `]`. In `f<([x=])=>T>(x)` the parser must
first decide whether the pattern starts a function type. During this
lookahead `completeParameterName` rejects a binding tree containing a
zero-width identifier. The generic call probe then fails.

After `...` the probe can supply an empty name or consume a private name.
An optional parameter with no name must consume its question mark.
In `f<(x,?:T)=>T>(x)` strict replay reports TS1003 at the question mark.
In `f<(x,:T)=>T>(x)` the probe stops before the colon and the call fails
to match. A private name cannot start the first parameter during function
type lookahead. In `f<new (#p)=>T>(x)` the constructor already requires
parameters, so strict replay reports TS18009 at the hash.

After a modifier or decorator the probe can keep the prefix and supply
an empty name. In `f<new (@d?:T=1)=>T>(x)` it also consumes the optional
marker, annotation and default. Strict replay reports TS1003 at `?`.
With no prefix, a reserved modifier word that cannot name the parameter
(`const`, `default`, `export` or `in`) consumes one token before the same
suffix. An ordinary parameter always gets the first attempt.

`Full.parameterList` takes the function's parameter context from its caller.
Entering `.parameters` saves the enclosing await flag in `parameterOuterAwait`.
The `.parameterModifiers` scope restores it and keeps the new function's
yield flag. In `async function* f(@d x = y) {}` the decorator has only
the yield flag. The binding and initializer have both flags. Entering
`.parameterBinding` also clears the top-level flag. Each nested signature
saves its own enclosing await flag.

The outer span includes both parentheses. The inner span starts after the
opening parenthesis and ends before trivia on the closing one. In `( /* */ )`
both inner offsets are 1. A trailing comma belongs to the inner span.
The parser preserves repeated `this` parameters and nonfinal rests.
An extra comma in `(x, /* */ ,y)` reports a syntax error at byte 10.

During type argument lookahead, `Full.probeParameterList` requires a real
opening parenthesis. It can continue past a missing comma and supply a
missing closing parenthesis before the arrow. In `f<(x:T y:U)=>T>(g)` the
strict replay reports TS1005 at `y`. A token such as `1` can start a type
but leave the parameter parser at the same byte. The probe consumes that
token alone. In `f<(x,1)=>T>(g)` this reveals the closing parenthesis and
the compiler reports TS1003 at `1`. In `f<(x,1,y)=>T>(g)` the second comma
stays available to the outer list and the generic call probe fails.
`probeParameterStep_hit` proves which tokens each step consumes.
`parameterList_hit` still requires real separators and delimiters in strict mode.

`Full.decoratorList` requires at least one decorator and keeps them in
source order. Each decorator node starts at `@` and retains the caller's
flags. Only its operand enters decorator context. In `@d[x]: T` the
decorator ends after `d`, leaving an array binding for the parameter.
In `@d?.[x] y: T` the optional access belongs to the decorator. In
`@(d[x])` the parentheses clear decorator context for the inner expression.
Call arguments also clear that context.

`Full.modifier` reads one of fifteen keywords. By default `const` is a
modifier only before `enum`, even across a line break. In `export const x = 1`
the modifier list ends at `export`. The `.typeParameterModifiers` scope
instead uses the same lookahead as `readonly`, so `<const T>` accepts
`const` as a modifier only when `T` is on the same line. This scope ends
before the name and constraint.
Check the following tokens before reporting an escaped modifier. The
spelling `o\u0075t` can name a parameter by itself. Before `T` it acts as
a modifier and gets TS1260. Most modifiers require a same-line follower.
`static`, `export` and `default` can cross line breaks. After `default`,
the pairs `async function` and `abstract class` still need both words
on the same line. `modifier_hit` proves that successful lookahead leaves
only the keyword in the trace.

`Full.typeParameters` opens with an ordinary `<` and closes with a single
`>` under the type delimiter goal. In `type A<T extends F<B>=C>=T` the
first equals sign starts the parameter default and the second starts the
alias definition. A plain parameter mark covers just its name. The
constraint and default have separate marks and separate optional fields.
The parser keeps empty lists, trailing commas and required parameters
after defaulted ones for the later grammar checks.

The modifier list starts before the first keyword's leading trivia and
ends before the name's leading trivia. The parameter node itself starts
at the first keyword. In `<in out>`, `out` names the parameter. In
`<in out T>`, both words are modifiers. A second `static` ends the list
before the parser checks for an escape in that keyword. In
`<static st\u0061tic extends T>` the escaped word is the name.

After `extends`, `-1` is a literal type while `+1` and `-x` are unary
expressions. In `<T extends +1 = X>` the compiler visits `X` before `+1`.
The Lean tree follows this field order. The marks and tokens follow source
order. TypeScript 6.0.3's `getChildren` throws on this combination.
For token comparison only, `sourceChildren` gives the compiler a shallow
copy with those two children in source order. The tree comparison still
uses the original node.

The diagnostic probe for a generic call can insert missing separators
and operands. For `f<A extends B ? T>(x)` it reaches the closing angle,
then strict replay reports a missing colon there. A plus following
`f<A extends B ? T : U>` vetoes the entire type argument list.

`Full.entityName` folds each dotted name into a `QualifiedName` with
the preceding name on the left. A terminal dot before `<` has its own
mark. In `F.\n<T>x` the type ends after the dot. `Full.typeReference`
can attach arguments only on the same line. The list in `F< >` is
present and empty. The inner list in `F<A<B,>>` keeps the trailing
comma. Every opening and closing angle uses the type delimiter goal.
The argument guard runs before the nested type clears await and yield.
`entityName_hit` accounts for the complete fold, including the final
dot when the next token is `<`. `typeReference_lineBreak` proves that
the trace ends with the name when the next token starts on a new line.
`Node.reference_eq_iff` distinguishes a missing list from an empty one.
`typeArguments_hit` locates both delimiters and the inner range, which
ends before any trivia on the closing angle.

`Full.typeQuery` reads `typeof` and an entity name. It attaches arguments
only when an ordinary scan sees a single `<` on the same line. In
`x as typeof A << y` the shift belongs to the expression. In `typeof A.B<>`
the empty list belongs to the query. A terminal dot in `typeof A.<T>`
belongs to the name mark and leaves the name node unchanged. A query
stops before a line break followed by `<`. `typeQueryArguments_miss`
proves both the shift and line break cases.

The query guard leaves `typeof import(...)` to `Full.importType`,
even across a line break between the two keywords. The `ImportType`
node records `isTypeOf` and starts at the first keyword. Its argument
uses the full type grammar. The dotted qualifier and type arguments
are independent. Both `import("m").A.B<T>` and `import(T)<U>` parse.
The type arguments must start on the same line as the preceding token.

`Full.importTypeAttributes` starts with the comma before the options
object. The `ImportAttributes` node spans the inner braces only.
It records the outer `with` or `assert` keyword and the line break
flag of the first token after the inner opening brace, even when
that token closes the list. An inner trailing comma belongs to
`elements`. An outer trailing comma belongs only to the token trace.
`attributePair_hit` locates the colon between the name and the
assignment expression. A quoted name preserves its string flags.

During diagnostic lookahead a missing name after a dot or `typeof`
leaves the following separator in place. In
`f<A extends B ? typeof X. : U>(x)` the probe can finish both branches.
The strict parse reports TS1003 at the colon. For
`f<A extends B ? ? : U>(x)` the second question mark needs an operand.
The colon cannot make it a standalone unknown type. Strict replay
reports TS1110 there.

`Full.typeStart` uses the same lookahead for a type argument and an
index. Inside one or more opening parentheses the next token can also
start a parameter. This admits `(await)` and `(yield)` in an async
generator even when the bare names would fail the argument guard.
In `f<(-1)>(x)` the minus starts a literal type. In `f<(+1)>(x)` and
`f<((-x))>(x)` the parser falls back to comparisons. Ordinary type
grouping outside these lists still accepts `(if)`.

`Form.malformedToken` recognizes an error inside a token after ordinary
trivia. For example, the hash in `T<(#)>` starts a private name, so the
group commits and reports TS1127 at the hash. In `T<(£)>` the currency
sign starts no token. The first error is TS1005 at the opening parenthesis.
The lookahead also recognizes malformed numbers, strings, templates and
unfinished identifier escapes. It skips no invalid trivia.
`malformedToken_replay` proves that peeking at the same byte reports
the original scanner error.

`Full.typeAhead` decides whether a type can start after a question mark.
The compiler probes use the end of the declared type in `let x:T? ...`.
When a type can start, the question mark stays outside `T`. Otherwise it
becomes a nullable suffix. The lookahead distinguishes a broken private
name from a broken literal. A bare `#1` fails the guard. Both `(#1)` and
`0x` pass. `typeAhead_hit` proves that successful lookahead leaves the
cursor and trace unchanged. `typeAhead_error` gives the decision for each
class of malformed token.

`Full.typeArgumentsInExpression` tentatively reads an argument list. Only
the outer closing angle uses the ordinary scanner. A shift or comparison
token there makes the probe miss. The following token can commit the
list as a call, a template, a line break, a binary operator or a boundary
where an expression cannot start. A single `<`, any token starting with
`>`, and single `+` and `-` tokens veto the list even across a line break.
The direct probes compare the list and the zero-width decision mark in
both dialects. A miss restores the cursor and leaves no marks or tokens.
`typeArgumentsInExpression_hit` proves that acceptance adds exactly the
decision mark to the list trace. `typeArgumentsInExpression_replay` gives
the original fallback result on a miss, including the trace and errors.
`typeArgumentsInExpression_angles` relates the split and ordinary scans
at the same position, including leading trivia. The follow test costs
at most eight scanner requests beyond the list itself.

`Full.expressionArguments` first tries the ordinary expression probe.
On a miss it can repeat the probe under `Scope.typeProbe`, which defers
errors on escaped type keywords. If the list and follow guard then
succeed, it replays the strict type argument rule for the error only.
The compiler reports TS1260 for `f<n\u0075mber>(x)` and accepts
`f<n\u0075mber>+x` as a comparison. `expressionArguments_hit` proves that
only the first attempt can contribute a successful tree and trace.
`expressionArguments_typeProbe_requests` excludes recursive retries
inside diagnostic lookahead.

The same lookahead can pass a private name after a dot, insert an
empty type reference at a comma and supply a missing `)`, `]` or inner
`>`. These insertions consume no tokens. In `f<A extends B ? F<K : U>(x)`
the probe closes `F<K` before the colon. The outer type argument list
still requires its own closing angle and must pass the follow test.
`typeClose_match` ensures a present closer always goes through its
ordinary reader, even during the probe.
Strict replay reports TS1003 after the private name, TS1110 at the
comma or TS1005 at the missing closer. In `f<T.#x>+x` the plus vetoes
the list, so the property access belongs to the comparison instead.
`typeItems_strict` and `typeClose_strict` show that the ordinary
rules still require the real items and delimiters.

`Full.functionParameterStart` recognizes `)` or `...` immediately after
the opening parenthesis. Otherwise it skips modifier keywords before
testing a name, `this` or a binding pattern. It leaves decorators for
signatures that already require parameters. In `(readonly T)` the keyword
is a type operator. In `(readonly T)=>U` it modifies the parameter.
An escaped modifier reports TS1260 only if the parser commits to the
function type. The name test runs in the original context.

`Full.callSignature` recognizes members beginning with `(` or `<`.
It treats `new` as a construct signature only before either opener,
even across a line break. This leaves `new: T` and `new?(): T` for the
property and method rules. An optional return annotation uses a colon.
An arrow in that position reports TS1005 even on the next line.
The signature spans its written terminator. Only the parameter list
enters ordinary function parameter context. The return predicate
sees the surrounding context again.

`Full.namedSignature` reads a property name and the optional question
mark once. A following `(` or `<` selects the method tail, even after a
line break. Otherwise the property tail retains its optional annotation
and initializer. In `x?: T = v` the compiler stores `type` before
`questionToken` in the property record and visits the question mark
before the type. The Lean layout follows the visit order.

`Full.indexAhead` distinguishes index signatures such as `[k: string]: T`
and `[k?]: T` from computed properties such as `[k]: T`. Index bindings
retain the surrounding yield and await contexts. Their modifiers always
clear the outer await flag. An empty parameter list and a trailing comma
survive parsing for later checks.

`Full.accessorSignature` recognizes a getter or setter only before a
property name, including across a line break. The method `get(): T`
and the property `set?: T` still use `Full.namedSignature`. The grammar
retains type parameters and setter return types. A following block selects
`getter_body` or `setter_body`, even on the next line.

`Full.typeMemberList` records each comma or semicolon on the member
that consumed it. The list itself never has a trailing comma flag.
The lookahead for a member permits `x?: T = value` and stops before
`x = value`. A modifier list can precede a named, index or accessor
signature. Call and construct signatures take precedence over names.

`Full.mappedAhead` selects a mapped type before a type literal when
it sees a signed `readonly` or a bracketed name followed by `in`,
with or without `readonly`. A signed modifier stores the sign as a node.
Its mark includes the following keyword or question mark. The binder
ends at its constraint, before any `as` remap. A mapped value takes an
ordinary semicolon or automatic insertion. A comma there is a syntax
error. Additional members stay in the tree for later checks.

In `f<(T,U>(x)` the probe starts a function type and strict replay
reports TS1005 at the angle. In `f<(1,U>(x)` it starts a parenthesized
literal type and reports TS1005 at the comma. Only a preceding `new`
or type parameter list can supply a missing parameter list. A missing
arrow still allows the probe to read the return type or predicate.
In `f<new Foo>(x)` this reaches the angle, so the parser reports TS1005
at `Foo`. In `f<new Foo()>(x)` the parentheses prevent the angle match
and the expression stays a comparison. `missingParameters_result` proves
that the insertion consumes no bytes or tokens. `callableTail_hit`
requires actual parentheses and an arrow outside the probe.

`Form.numberAhead` skips ordinary trivia and tests the numeric prefix
without committing a token. It costs one scanner request and leaves
both cursor and trace unchanged. `numberAhead_iff` covers valid and
malformed numeric starts. `numberAhead_scan` proves that a normal scan
there uses the numeric reader. In `T<-0x >` the minus starts a literal
and the error is TS1125 immediately after the x. In `T<-# >` there
is no numeric start and the first error is TS1005 at the minus.

`Full.arrayLiteral` takes its `multiLine` flag from the token immediately
after the opening bracket. In `[x,,]` the first comma separates entries.
The second belongs to the elision and also sets the trailing comma flag.
`elision_comma` proves that the node has zero width before any trivia
while its mark and token trace extend through that comma. `arrayItems_order`
proves that children occur in source order inside the list, provided each
child's span lies within the bytes its rule consumed. Array members and
spread operands inherit the enclosing restriction on `in`.

`Full.arguments` accepts empty lists and trailing commas. An argument
can be an assignment expression or a spread. Both clear decorator
context and permit `in`, even in `for (f(x in y);;);`. The callee and
call keep their original context. `arguments_hit` locates both
parentheses and the inner list separately. In `f(x) (y)` the second
suffix mark starts at the space. The second call contains the first
call as its callee. `access_spans` and `accessSuffixes_order` prove that
calls, tags, properties and bracket accesses keep the same starting
byte and end at successive suffix boundaries.

`Full.propertyAccess` accepts all word tokens and private names.
After a dot and a line break, a name followed by another word on
the same line causes TS1003 at the end of the dot. This includes
`a.\nx in y` but excludes `a.\nx\nin y`. See `propertyPart_result`.
When the name is missing at EOF, the error is before any trailing
trivia. An unexpected token instead gets the error at its own start.
The same missing-name rule applies after `new.` and `import.`.

`elementAccess_hit` proves that the index permits `in`, both brackets
belong to the trace and the closing bracket ends the suffix. An empty
index gets TS1011 immediately after the opening bracket. A missing
closing bracket gets TS1005 after trivia. Ordinary bracket access stops
in decorator context, leaving the bracket for the enclosing rule.

`Full.memberExpression` parses the constructor after `new`. It can
take property, index, non-null, type argument and tagged template suffixes. The first ungrouped
argument list belongs to `Full.newExpression`. In `new new F()` only
the inner constructor has arguments. The outer list is absent, while
the inner list is present and empty. Subsequent calls and accesses
attach to the constructed value. The `new_expression.constructor`
mark ends before any trivia on the opening parenthesis. A `?.` at
that boundary reports TS1209 at the start of the token.

`instantiationSuffix_hit` locates the committed list and its mark before
the next suffix. A property immediately after an instantiation gives
TS1477 at the opening angle in `f<T>.x` and `f<T>?.x`. Grouping the
instantiation in `(f<T>).x` permits the property. A missing property
name or a private name after `?.` has its own earlier diagnostic.
In `new C<T>?.x` the constructor rule reports TS1209 first.

`Full.optionalChain` starts with `?.` and one property, index, call
or tag. Only that first node carries the question dot token. Later
members retain the optional chain flag. In `a?.b!!.x` the two non-null
assertions also carry the flag because the property continues the chain.
In `a?.b!!`, `a?.b!!?.x` and `a?.b!!` followed by a tag, both assertions
are ordinary suffixes. A new `?.` starts a separate group.
`Suffix.steps` proves the span and flags of each node as the group is
built. `optionalChain_order` proves that suffix ends strictly increase
through the final byte boundary. `chainContinuation_rollback` shows
how to replay the same tokens as ordinary non-null assertions when
no member follows. After the property lookahead succeeds,
`chainProperty_private_before` places TS18030 at the byte after the
dot, before any leading trivia or a later malformed suffix.

After `?.`, a committed type argument list needs a call or tagged
template. The `optional_suffix.generic_call` and `generic_tagged` marks
start before the opening angle's trivia and end after the entire suffix.
In `f?.<T>` the missing parenthesis gives TS1005 at EOF. In `f?.<T>[i]`
the list probe declines and the missing name gives TS1003 at `<`.
In `a?.b!!<T>(x)` both assertions carry the optional chain flag.
With a template in place of `(x)`, both assertions and the tag
stay outside the chain. In `f<T>?.<U>(x)` the call has type argument
`U` and its target is an instantiation with type argument `T`.

`Full.objectLiteral` accepts property assignments, shorthand properties
with or without defaults, and spreads. A shorthand key must be a valid
identifier reference in the current scope. A computed key keeps the
entire expression, including a comma in `[a,b]`. Both computed keys and
property values allow `in`. Object spreads inherit the outer restriction.
`propertyList_order` applies `commaItems_order` to show strict separation
of member spans given containment of each member in its consumed range.
The list rejects a leading decorator on any member. In `{get(){}, get x(){}}`
the first member is a method and the second is a getter.

`Full.bindingName` accepts binding identifiers and nested array or
object patterns. In `{x, k: y}` the first element has no separate
property name. The second keeps `k` and `y` as distinct children.
`Node.binding_inj` shows that the rest token, property name, binding
name and initializer can be recovered independently. Holes have no
binding fields. Both patterns allow `in` within the list, even when
the pattern itself occurs in a `for` initializer. A rest element
can have a default or trailing comma in the raw tree. Restrictions
on their use belong to the later checks.

`Full.BinaryOp` pairs each of the 42 binary operator tokens with a
distinct tree kind, including assignment and comma. The probe scans
each operator between two identifier references and calls `Node.binary`
directly. It compares all three children and their tokens in both modes.
In `((a,b))?x:y` retain the two parenthesized expressions and the comma,
question and colon tokens. The conditional's two flow fields are absent.

`Full.updateExpression` takes one prefix or one same-line postfix
operator. The prefix commits to a left-hand side and allows a line break.
Both node kinds store the operator as a scalar and the operand as their
only child. `updateOperand_lineBreak` proves that a preceding line break
on the next token leaves it untouched, including after a block comment.
In `x\n++y` the first update ends immediately after `x`.

The same line-break guard applies to the non-null assertion in both
a constructor and an ordinary expression. `nonNullSuffix_hit` proves
that a successful suffix consumes exactly one same-line `!`.
`nonNullSuffix_lineBreak` proves that after a line break the unary rule
can read that same token at the original position. The probes compare
both expressions and check that the inserted terminator consumes no
bytes, including when a comment contains the line break.

`Full.unaryExpression` recurses for `+`, `-`, `!`, `~`, `delete`, `typeof`
and `void`. The first four use a scalar operator. Each keyword has a
distinct node kind. `Full.powerBase` checks the first token of the
operand when the next token is `**`. In `await++ ** y` the first token
still rules out exponentiation even if `await` was an identifier.
`exponentiation_error` proves that this error points to the first
token after trivia, independently of the right operand. The probes
compare the start of TS17006 in both dialects.

`Full.typeAssertion` is available only in TS. It consumes an ordinary
`<`, a type, a single `>` under the type delimiter goal, and a unary
expression. In `<A<B>>x` the two closing angles belong to different
rules. The type clears the enclosing await and yield flags and the
operand restores them. The compiler stores the expression field first
but visits the type first. In `<T>x ** y`, TS17007 points to the
opening angle. Both `(<T>x) ** y` and `x ** <T>y` parse successfully.
When the operand is missing, TS1109 points to the next token or, at
EOF, the position before trailing trivia.

`Full.awaitHead` accepts `await` in an await context. Outside it,
`sameLineOperand` requires a following identifier, private name, keyword,
number, BigInt or quoted string without a preceding line break.
`awaitExpression_hit` proves that the following token is only a probe.
The operand runs from the end of `await` and supplies the remaining trace.
In an ordinary function `await /x/g` uses division twice. An async function
reads the operand under the regex goal. `make ts-tree-probes` checks both
forms inside ordinary, generator, async and async generator bodies.

The direct `Full.yieldExpression` rule uses `sameLineOperand` outside
generators. Inside a generator, a line break before the next token
ends a bare yield. A same-line star commits to delegation and allows
a line break before its operand. `yieldExpression_lineBreak` proves
the bare node, end position, tokens and mark. `Kind.layout` gives
traversal order, with the star before the operand. `Kind.fieldKeys`
gives raw key order, with the operand first. `Kind.fieldKeys_perm`
checks that the two orders describe the same fields for every kind.

`Full.logicalOr` starts the precedence levels for the 25 binary
operators with expression operands. Each level marks the head and each
suffix separately. A suffix starts before the operator's leading trivia
and ends after its right operand. Exponentiation recurses on the right.
The other levels fold left, with `||` and `??` on the same level.
The `in` suffix requires `allowIn`.
`make ts-tree-probes` compares the trees, tokens and both
suffix marks for all 25 × 25 ordered pairs in each dialect.

The nine `relational.after_*` alternatives track the operators that can
resume after a type operand. In `x as number + y` the assertion ends
at `number` and the addition ends at `y`. In `x + y as number` the
addition ends at `y` and the assertion ends at `number`. Keep both
boundaries in the trace. The compiler probes in
`tools/typescript/probe_assertions.mjs` exercise both orders.

`Full.assertionSuffix` accepts `as` or `satisfies` without a preceding
line break, then a type and any tighter operators. `Assertion.tail_hit`
identifies the exact keyword and type ranges. A line break before
the keyword leaves it available to start a statement. An escaped
operator gives TS1260 at the keyword. `assertionSuffix_hit` proves
that the tighter operators fold over the assertion. The right operand
of `**` still recurses through exponentiation.

The comparison tests both orders with all 25 expression operators
in both dialects. A literal type keeps `<` and `<<` available after
the type. Parenthesize the assertion before `&` and `|` to keep
those operators outside the type. The ungrouped forms use the
intersection and union rules.

`Full.expression` clears decorator context and folds commas to the left.
Each pair of parentheses builds its own node. Inside a `for` initializer,
parentheses and the true arm of a conditional permit `in`. The false arm
retains the outer restriction. Both arms call `assignment_expression`,
so `a?b:c?d:e` nests the second conditional in the false arm.
The direct probes compare these expressions in TS, TSX and declaration files.

`Full.assignmentExpression` tries yield first. `assignment_hit` proves
that only a miss permits the conditional and assignment alternatives.
The operand of a yield is itself an assignment expression. In
`yield x=y,z`, the comma belongs to the enclosing expression. In
`x + yield in y` outside a generator, `yield` is an identifier.

`Full.assignmentFallback` tries an assignment suffix only when the
head's kind passes `Kind.isLeftHandSide`. This is a raw parse decision.
For example, `1 = b` parses and needs a later target check. In `a+b=c`
the expression ends before `=`. A recognized operator commits to a
recursive assignment on the right. `assignmentFallback_hit` proves that a
successful parse either stops on a disabled or absent operator or uses
that recursive result as the right child. The tree probes compare all 16 × 16
ordered pairs in each dialect and check the head predicate on every
kind in the tree schema. Each suffix has its own mark through the right
operand and a nested operator mark ending at the token boundary.

`Full.expression_associativity` proves that every successful expression
folds its comma operands to the left. Within each operand, assignments
and conditional false arms fold to the right. `AssignmentChain` records
the actual subparses and the context of each true arm. For example,
`a=b?c:d=e,f,g` groups as `((a=(b?c:(d=e))),f),g`.

The `keywordToken` field of a `MetaProperty` is a scalar constrained to
`kwNew` or `kwImport`. The name is its only child. In `new.#x` the compiler
constructs an `Identifier` node from a `PrivateIdentifier` token. A JSX tag
or attribute starting with a hash has an identifier node and token.
The source file's two import flags are parser hints. For example,
`import.foo` sets `PossiblyContainsImportMeta` even in a script.

`Full.superExpression` requires a following `(`, `.` or `[`. The direct
`super_keyword` rule also handles the unrestricted primary in `new super`.
`Full.importHead` accepts a following `(` or a single `<` even in
`import < x`. The lookahead leaves the next token and its trivia for the
enclosing rule. After `import.` or `new.` the grammar commits to an
`identifier_or_keyword`. A private name here produces an identifier node.
Validate the spelling of a meta-property separately after parsing.

`Full.primaryExpression` delegates literals to the `literal` rule.
`Full.propertyName` shares the numeric, BigInt and string actions and
accepts all 84 word tokens as identifiers. The same `true` token gives
a `TrueKeyword` in `return true` and an `Identifier` in `({true: 0})`.
Only the primary rule tries the regex goal. The direct probes compare
the selected subtree and its token with leading trivia.

The literal array compares all seven leaf kinds in one file. Preserve the
raw number and BigInt spellings. The compiler normalizes their text, so
`literalChecker` verifies that value with an independent scan of the same
source range. Strings also compare their decoded UTF-16 units, including
isolated surrogates. The regular expression keeps its original spelling.

The direct `literal` probes run the full grammar's literal and terminator
rules in TS, TSX and declaration files. The test driver supplies the
expression statement and file wrappers, checks the literal's mark and
compares the complete tree and token trace through EOF. The raw literal
rule preserves escape flags on keywords for the later file check.

`Full.run_literal` proves that at any positive depth the ordered literal
grammar gives the same answer as looking up one ordinary token and
rescanning only `/` or `/=` under the regex goal. `Full.ordinaryLiterals`
supplies both the grammar and the lookup. The proof covers lexical errors,
misses, tree actions, token flags and the exact alternative mark.
`Full.NameEval` gives the corresponding single-scan equations for ordinary
names. `Full.run_private_name` covers the private identifier token.

Run `make ts-tree-probes` for the semicolon comparison. Determine whether
an expression continues before invoking `terminator`. A written semicolon
owns its leading trivia. `automatic_semicolon` peeks at the next token
and leaves its trivia untouched. It accepts EOF, a closing brace or a
preceding line break, including one in a block comment. After `do … while`,
`do_while_terminator` also allows a same-line omission. Both `for_separator`
positions in a classic `for` header require a written semicolon.

`type_member_terminator` takes a comma before trying `terminator`.
In `type F = { ()\n, new(): F }` the first signature includes the comma
and its leading line break. Without the comma the signature ends at
the closing parenthesis and the next member owns the line break.
`Full.typeMemberReply` records the token and the nested marks in each case.

The comparison supplies the byte where the enclosing production finishes
its operand. It compares Rust and Lean with the compiler's statement and
delimiter boundaries, including the reason for insertion and every committed
token. `Full.TerminatorStep` gives the decision at each depth. A type member
can take a comma at depth one, a semicolon at depth two and an inserted
separator at depth three. `Full.termination_exact` proves that every non-exhausted
call agrees with `Initial.termination` and the expected token and rule traces,
including on a miss or scanner failure. `Full.implicit_termination` proves
that insertion leaves the cursor unchanged and contributes no tokens.
The compiler parses a line break before `=>` and reports TS1200 later.
After `throw`, a line break can leave a zero-width operand with later TS1142.

`check::property_key` reads the member name used by the object, class and overload
checks. `Named` and `Owned` in `Check/PropertyName.lean` relate it to
`Node.propertyKey` and `Node.memberKey`. Numeric names go through
`check::number_key`, which rounds with fixed-width integers. `number_key_spec`
proves that its text is that of `Full.NumberKey.read`, sign included. The object
check compares a fingerprint before the full name. `fingerprint_spec` shows that
equal names have equal fingerprints, so skipping a pair is sound.

After an overload signature, a neighbour with a body and a name that needs type
information settles the check without an issue. `class C{f();[x](){}}` passes
here, while the compiler resolves `x` and reports TS2389. The object and class
checks scan siblings for each member and can take quadratic time. The overload
check still passes over the whole sibling list for each member, at a much lower
cost per sibling. A member without a readable name, such as `[x](){}`, has no
fingerprint and is compared with every sibling that has none. For an ambient function
at file or module level, `reexports` scans all siblings. Both cases are quadratic.

`dynamic_name` refuses a computed name that is not a literal, a signed number or
a dotted name in the places where the compiler reports TS1164 to TS1170.
`form_check` covers twelve small restrictions, such as `if (x);`, a line break
before `=>` and `x as const`. For a property or element access before `as const`
the compiler needs symbols, so this check accepts it.

## Python architecture

The shape follows ruff's hand-written lexer and parser and ty's data conventions, except in the
three places marked "differs from ruff", where a simpler design makes the proofs tractable.

### Pipeline

```text
source bytes -> tokenize -> token list -> parse -> tree -> check
```

- Each stage is one module with one entry function, and a pure function of its input.
- `tokenize(source) -> Result<Tokens, LexError>` produces the whole token list before parsing
  starts. Differs from ruff, which lexes on demand and rewinds the lexer for lookahead. Here
  lookahead is reading `tokens[i + 1]`, and "the tokens rebuild the source" is a theorem about the
  tokenizer alone.
- `parse(source, tokens) -> Result<Tree, ParseError>` walks the token list by index and never
  calls back into the tokenizer.
- `check(source, tokens, tree) -> Result<(), ParseError>` runs after `parse` and refuses what CPython
  refuses inside its actions (Check pass). `parse_checked(source, tokens)` combines both stages
  so that the parser can tell the checker when the tree has no patterns.
- Valid Python only: the first error is returned as a value. Differs from ruff, which recovers
  from errors and re-lexes. There is no recovery context, no re-lexing and no partial tree.
- Files, threads, caching and the command line live in other crates, outside the verified core.

### Module layout of `seedbed_python`

```text
src/
  lib.rs                        entry functions, nothing else
  text.rs                       TextSize, TextRange
  token.rs                      TokenKind, TokenFlags, Token, Tokens
  lexer.rs                      tokenize and the per-token dispatch
  lexer/cursor.rs               position over &[u8], peeking, advancing
  lexer/encoding.rs             byte order mark, NUL and UTF-8 check, encoding declaration
  lexer/indentation.rs          indentation stack, Indent and Dedent
  lexer/interpolated_string.rs  f-string and t-string context stack
  lexer/keywords.rs             keyword lookup
  lexer/name.rs                 names, UTF-8 decoding, binary search in the XID tables
  lexer/number.rs               number literals
  lexer/string.rs               string and bytes literals: prefixes, quotes, bodies
  lexer/xid.rs                  XID_Start and XID_Continue ranges, generated by tools/gen_xid.py
  tree.rs                       Tree, NodeId, node types, generated by tools/gen_tree.py
  parser.rs                     parse, Parser state, memo table, at, descend, seed growing, gathers
  parser/action.rs              node building, ported from CPython's action helpers
  parser/dispatch.rs            Rule and its sub-enums, one match per enum, generated by tools/gen_dispatch.py
  parser/statement.rs           statements and blocks
  parser/expression.rs          expression rules, atoms, calls, comprehensions
  parser/argument.rs            call arguments
  parser/compound.rs            compound statements and blocks
  parser/comprehension.rs       comprehensions and generator expressions
  parser/definition.rs          function and class definitions
  parser/display.rs             groups, tuples, lists, sets, dicts, slices
  parser/import.rs              import statements
  parser/lambda.rs              lambda and its parameters
  parser/parameter.rs           function parameters, annotations and `default`
  parser/pattern.rs             match patterns
  parser/string.rs              strings, f-strings and t-strings
  parser/target.rs              assignment and deletion targets
  parser/type_param.rs          type parameters
  check.rs                      the check pass after parse: parse_checked, check and its six checks
  error.rs                      LexError, ParseError
```

Every rule has a function, all 199 written, so `pending_functions.txt` and `pending_proofs.txt` are empty. Some rules sit in
another file than the table names (`statement.rs` and `expression.rs` hold the rules written first, some of which
belong to a later file of the table).

### Tokens

- `tokenize` owns the lexer state for the whole file. `lex_step` and its helpers take
  `&mut Lexer` and update it in place. If a step returns an error, the caller discards the state
  and reports the first error.
- The token vector starts empty, with room for one token per four source bytes up to 65,536
  tokens. This caps the initial allocation for large strings and comments. The vector grows
  as needed. `token_capacity_spec` proves the bound on the requested initial capacity.
- `lex_token` scans for a string prefix only when the first byte can start one. A plain quote
  starts a string immediately. Only names of 2 through 8 bytes can be hard keywords.
  `name_kind_outside` checks that bound against the keyword list.
- A token is `kind` and `range`, never text. Names, numbers and string contents are read
  from the source through the range when needed.
- Token kinds follow CPython's `Grammar/Tokens` names: `Lpar`, `Rpar`, `Lsqb`, `Rsqb`, `Lbrace`.
  `tools/diff_tokens.py` maps `token.EXACT_TOKEN_TYPES` to them.
- The longest operator wins: `**=` is one token, `....` is `Ellipsis` then `Dot`. `<>` is `Less`
  then `Greater`. A lone `!` is `Exclamation` inside an f-string or t-string and an error outside.
- A `Number` is an integer in base 10, 2, 8 or 16, a float or an imaginary number, with single
  underscores between digits and after a base prefix, as CPython's `Parser/lexer/lexer.c` reads
  it. A digit, or a `.` before a digit, starts one. A non-zero decimal integer has no leading
  zero (`00` is fine, `012` is an error, `012.5` and `012j` are fine). After a number, a name
  character is an error, except where `verify_end_of_number` lets a keyword follow directly: the
  words `and`, `else`, `for`, `not`, `or` ending there, or a word starting with `if`, `in` or
  `is` (`1if x else 2`, `[1for y in z]`). Every number error is `UnexpectedByte`, at the
  offending byte, or at the start of the number for a leading zero (`012`).
- A `Name` starts with an `XID_Start` character or `_` and continues with `XID_Continue`
  characters. `lex_token` dispatches on the first byte. For ASCII letters and `_`, it checks
  for a string prefix when applicable, then starts scanning the name after the first byte.
  `CONTINUATION_CLASS` maps each byte to 0 (stop), 1 (consume one ASCII byte), or 2 (decode
  and check Unicode). `Proofs/Lexical/NameClass.lean` checks all 256 entries against the
  lexical specification. Outside ASCII the bytes are decoded as UTF-8 by hand in `lexer/name.rs`. A byte that
  does not start a valid sequence (a stray continuation byte, an overlong form, a surrogate, a code
  point above U+10FFFF, a cut-off sequence) or a character that cannot start a name (`€`, U+00A0,
  `·`, a combining mark) is `UnexpectedByte` at its first byte. The character classes are sorted,
  merged code point ranges in `lexer/xid.rs`, which `tools/gen_xid.py` writes from Python 3.14's
  own `str.isidentifier` on `ch` and on `"a" + ch`, so `Other_ID_Start` (`℘`, `℮`) and
  `Other_ID_Continue` (`·`) are included. To keep the `Array.make` length proofs for the XID
  tables within Lean's recursion limit, each table is split into constants of 100 ranges.
  A generated `if` chain picks the one
  constant whose ranges can hold the code point before the binary search. Keywords are looked up
  on the whole name, so `ifé` is a `Name`. After a number, only an ASCII name character is an
  error, as in `verify_end_of_number`: a byte at or above `0x80` ends the number and starts the
  next token, so `1é` is a `Number` then a `Name`. Names are not normalised to
  NFKC: `ﬁ` is a `Name` of its own three bytes, as `tokenize` gives it.
- A `String` is one token from its prefix to its closing quote. The prefix is `r`, `u`, `b`,
  `br` or `rb` in any letter case, or none; the quote is `'`, `"`, `'''` or `"""`. As in
  CPython's lexer, `scan_prefix` reads letters from `bBrRuUfFtT` while none repeats, and only a
  quote right after them makes a string: `rbr''` and `bb''` are a `Name` then a `String`, `rb`
  alone is a `Name`. A prefix that combines `u` with anything (`ub''`, `Ur''`, `bru''`), `b` with
  `f` or `t`, or `f` with `t` is `UnexpectedByte` at the start of the prefix, as python3.14 refuses
  it in `tokenize`. Escapes are not decoded: a backslash hides the next character, in raw strings
  too (`r'\''` is one string, `r'\'` is unterminated), and a hidden `\r\n` counts as one
  character. A single-quoted string may not hold a raw `\n` or `\r` unless a backslash hides
  it. A triple-quoted string spans lines, and its line ends are not `Newline`,
  `NonLogicalNewline` or indentation. The scanner can skip 16 ASCII bytes together when none
  is the opening quote character, a backslash or a carriage return. After a failed block check
  it processes characters individually through that block before trying another.
  An unterminated string, a line end in a single-quoted one,
  or a backslash as the last byte of the input is `UnexpectedByte` at the opening quote. Outside
  ASCII, a `str` literal must hold valid UTF-8 (decoded with `name::decode`), and a bytes literal
  may hold only ASCII bytes (`b'é'` is refused here, where python3.14 refuses it only in
  `compile`); both errors are at the offending byte.
- An f-string (prefix `f`, `fr` or `rf` in any letter case) is `FstringStart` (prefix and opening
  quote), `FstringMiddle` for each run of literal text, the ordinary tokens of each replacement
  field from `Lbrace` to `Rbrace`, and `FstringEnd` (the closing quote); a t-string the same with
  the `Tstring` kinds. Each token's range is its source bytes: `{{` and `}}` stay doubled inside a
  middle token. A `:` at the field's own bracket depth starts the format specification, lexed as
  text that may hold nested fields. Open strings are a stack of contexts in
  `lexer/interpolated_string.rs`, at most 149 deep (`TooManyNestedStrings`).
- Braces in a format specification follow CPython's `in_format_spec` flag in
  `Parser/lexer/lexer.c`. Right after the `:`, `{` always opens a nested field, so `f'{x:{{b}'`
  is a field holding a set and is refused. Once a nested field of the specification has closed,
  the context is `Part::ResumedSpec` and `{{` is a literal `{` again: `f'{x:{y}a{{b}'` has the
  middle `a{{b`. A `}` inside a specification always closes a field, so `f'{x:{y}a{{b}}c}'` is
  refused at the second `}`. Fields nest at most three deep inside one string, counting each field
  opened inside a specification: the fourth is `TooManyNestedFields`, CPython's "expressions
  nested too deeply". A string nested inside a field starts its own count.
- Two inputs are refused here that python3.14's `tokenize` lets through and only `compile`
  refuses: a closing bracket that ends a field (`f'{)` tokenizes as `FSTRING_START`, `LBRACE`,
  `RPAR`) and the closing quote inside a format specification (`f'{x:'}` tokenizes with
  `FSTRING_END` before the `}`). Here the first is `UnmatchedBracket` and the second
  `UnexpectedByte`, each at that byte.
- `tools/diff_tokens.py` normalises CPython's middle tokens before comparing: it drops empty
  middles (CPython emits one before each `}` that closes a nested field), extends a middle over
  the second brace of a doubled pair, which CPython's ranges skip, and joins middles that touch,
  because CPython ends a middle at each doubled brace and seedbed keeps the run of text as one
  token. Ranges cannot agree after a lone carriage return inside a triple-quoted f-string or
  t-string: CPython's positions count it as a line break and every later range in that string
  ends short (`x = rf'''\t\r=\n'''` has the middle at 9..12 in CPython, 9..14 here). The fixtures
  avoid that case.
- The source text is checked in `lexer/encoding.rs` before the first token, as CPython's
  `Parser/tokenizer/helpers.c` and `tokenize.detect_encoding` do. A NUL byte anywhere is `NullByte`
  at that byte. Every byte belongs to valid UTF-8, comments included (`name::decode`); the first
  byte of a bad sequence is `UnexpectedByte`. So a byte at or above `0x80` outside a name, a
  string or a comment is still `UnexpectedByte` from the dispatch, as before.
  `check_text` skips a block of 32 bytes only when all bytes are in `1..=127`. Otherwise
  `check_window` validates individual characters for up to 1024 bytes, finishing any character
  that spans the boundary. This avoids checking overlapping blocks on text with many non-ASCII
  characters. The last partial block uses the same character decoder.
- A UTF-8 byte order mark as the first three bytes is a `ByteOrderMark` token (`0..3`), not
  significant, so the parser skips it like a comment; line 1 and its indentation start after it.
  U+FEFF anywhere else is `UnexpectedByte`: `compile` refuses it, though `tokenize` lets it
  through. `tools/diff_tokens.py` expects the token when `tokenize.detect_encoding` reports
  `utf-8-sig`, and starts line 1 after the mark, because CPython's columns on that line do not
  count it.
- An encoding declaration is read on line 1, and on line 2 only when line 1 is blank or a comment
  (after spaces, tabs and form feeds it ends, or holds `#`, `\r` or `\n`). For this check lines
  end at `\n` only, as `tokenize.detect_encoding` (the oracle of `make tokens`) reads them, so
  `# x\r# coding: latin-1` is one line and its declaration counts. The interpreter differs: it
  ends a line at a lone `\r` first, so `\r# coding: ascii\nx = "é"\n` is accepted here and by
  `detect_encoding` (UTF-8) but refused by python3.14 ("'ascii' codec can't decode"), and
  `#!\r#\r# coding: latin-1\nprint("ok")\n` is refused here (`UnsupportedEncoding` at 15, the
  declaration being on line 1) and read as `iso-8859-1` by `detect_encoding`, but python3.14 runs
  it, its declaration being on line 3. Both differences are intended. The token stream is not read
  this way: there a lone `\r` does end a line (below).
  The line must hold, after blanks, `#`, and then the first `coding` followed by `:` or `=`, any
  spaces or tabs, and at least one ASCII letter, digit, `-`, `_` or `.` gives the name, which is
  CPython's `^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)` with ASCII `\w`. CPython's `get_normal_name`
  folds `utf-8` or `utf_8` in any case to UTF-8, alone or followed by `-` or `_` and anything
  (`utf-8-unix`, `utf_8_sig`). This is the only form allowed after a byte order mark.
  Without a mark the codec aliases include `u8`, `utf`, `utf8`, `cp65001`, `utf8_ucs2`,
  `utf8_ucs4`, `utf_8` and `utf_8_sig`. Alias matching ignores ASCII case, trims runs of
  hyphens and underscores at both ends and merges internal runs into one underscore.
  A single period can also separate `utf8` from `ucs2` or `ucs4`. All other names give
  `UnsupportedEncoding` at the first byte. Seedbed reads UTF-8 only, so `latin-1` and
  `ascii` are refused even when CPython could decode them.
- Comments are tokens. Whitespace is the gap between two neighbouring token ranges. Every byte of
  the input belongs to exactly one token or one gap, so the source can always be rebuilt.
- `Newline` ends a logical line; `NonLogicalNewline` is a blank line or a newline inside brackets.
  The tokenizer decides between them from the bracket nesting depth, the fields of f-strings
  included (CPython's `tok->level`), and from whether the logical line has a token other than a
  comment. In the token stream a line end is `\n`, `\r\n` or a lone `\r`, as the interpreter reads
  them; only the encoding declaration above is looked for on lines ending at `\n`. A backslash followed by a line end joins two
  lines, between tokens and in the leading whitespace; any other backslash outside a string or a
  comment is `UnexpectedByte` at the backslash, and so is a joining after which the input ends
  (CPython's "unexpected EOF"). At the end of the input an open f-string or t-string is refused at
  its opening quote and an open bracket is `UnclosedBracket` at the end; then a final line with
  no line end gets an empty line end token at the end, `Newline` when its logical line has a
  token, `NonLogicalNewline` otherwise (CPython adds the missing `\n`); then a `Dedent` for each
  open indentation level, and `EndOfFile`.
- `Indent` and `Dedent` come from an indentation stack that tracks columns and characters
  separately, so inconsistent tabs and spaces are an error. Their ranges include the leading
  whitespace. The two columns are CPython's `col`, where a tab moves to the next multiple of 8,
  and `altcol`, where a tab counts as 1; a form feed in the leading whitespace sets both to 0.
  The scanner counts initial groups of four ASCII spaces in both columns at once, then
  continues one character at a time. When the leading whitespace holds a joining, the column
  at the first backslash whose column is not 0 is the line's indentation in both columns
  (CPython's `cont_line_col`). Blank lines,
  comment-only lines and lines inside brackets have no indentation. A larger column is pushed with
  one `Indent`, from the start of the last physical line of the leading whitespace to the first
  token, unless 99 levels are open (`TooManyIndentLevels`, CPython's `MAXINDENT` of 100 entries)
  or its character column is not larger too (`InconsistentTabs`). A smaller one pops every larger
  column with an empty `Dedent` at the first token, and must then equal the top in both columns
  (`InconsistentDedent`, `InconsistentTabs`). A column above `2^31 - 1` is `IndentTooWide`,
  seedbed's guard against overflow. These errors are at the first token of the line.
- f-strings are split into start, middle and end tokens with ordinary tokens for the expressions
  between them, driven by a stack of string contexts.
- Hard keywords are their own token kinds, `Kw` plus the capitalised word (`KwPass`, `KwFalse`),
  looked up in `lexer/keywords.rs` after the name is scanned; the four soft keywords (`match`,
  `case`, `type`, `_`) are `Name` tokens that the parser recognises by their source text, as
  CPython does.
- The parser sees only significant tokens; comments, non-logical newlines and the byte order mark
  stay in the list for everything built on top.
- `TokenKind::name` has one arm per kind and passed 100 lines with `ByteOrderMark`; it carries
  `#[expect(clippy::too_many_lines)]`, since a match without a wildcard arm cannot be split.

### Parser

- One `parse_<rule>` function per rule of `python.gram`, alternatives tried in grammar order, in the
  manner of CPython's generated parser; the parser is hand-written and proved rule by rule.
- A node's range starts at its first token and ends at the end of the last significant token
  consumed, so trailing newlines are never part of a node.
- A position in the parser is a `usize` index into the significant tokens, a cursor like the
  lexer's byte index. Rules take it and return the index after the last token they consumed. It
  is never stored in the tree: nodes keep byte ranges.
- Every loop consumes at least one token per iteration, so the token index is the termination
  measure. Recursion is bounded by a depth budget, `MAX_DEPTH` in `parser.rs`, that fails with
  `TooDeep` as an error value. Every function on a recursion cycle of the call graph calls
  `descend`, or sits a constant number of frames below one that does.
- The parser state is passed as `&mut Parser` and a rule returns `Result<Option<Hit<T>>, _>`, so
  a frame holds no copy of the state.
- `InvalidSyntax { offset }` carries the byte offset of the first token that `file` could not
  consume: the start of the first statement the `statements` loop failed to parse, or 0 for a token
  list that is unusable. `parse` finds it by running `statements` once more after `file`
  returns no match. CPython reports the furthest token it read, which is later; the only rule-level
  source of `InvalidSyntax` is `forced` (a forced `':'`), so there is no state to track a furthest
  token in.
- `parse` refuses a token list that is empty or does not end with `EndOfFile`. Then every rule
  is entered at a position below `memo.rows.len()`. A rule only steps past a token it has checked,
  and no rule but `file` steps past `EndOfFile`. `start_parser` also refuses a token list with
  more than `MAX_TOKENS` (1431655765) significant tokens with `TooLarge`, the third conjunct of
  `Room` (`3 * tokens.length <= U32.max`). It keeps the dot count of `import_from` inside `u32`.
- `MAX_DEPTH` is 1200. The whole-file tests accept 60 nested parentheses, 56 list displays,
  70 calls, 53 comparisons, 49 f-strings or t-strings and 588 unary minus operators. The
  limits depend on the surrounding syntax and which rules already have a memo entry.
  At 200 open brackets the lexer can reach its own limit before the parser runs out of depth.
  The Lean bound for `TooDeep` remains half the budget, now 600.
- The workspace dev profile sets `opt-level = 1` for `seedbed_python` to keep recursive
  frames small with debug assertions and debug information enabled. The release profile is
  unchanged. With rustc 1.96 on Linux ARM64 the library suite first passed in 16 KiB steps
  at 320 KiB per thread with this profile and 1232 KiB with optimization disabled. Build
  with `cargo test -p seedbed_python --lib --no-run` before setting
  `RUST_MIN_STACK=1048576` for the test run so the limit applies to the tests alone.
  An unoptimized build can exceed that stack size. A downstream workspace controls its own
  profiles and should check its stack allowance separately.

#### Historical stack measurements at the previous budget

The following measurements predate the current dev profile and depth limit.

- `MAX_DEPTH` was 800, measured so that `parse` fits in the smallest default stack, a 2 MiB
  spawned or `cargo test` thread, in a debug build, with more than half of it to spare. In
  debug, a level of plain parentheses costs 20 budget units and 21.6 KiB of stack (1106 bytes a
  unit); the costliest cycle is a comparison around parentheses, `x < (x < (...))`, with `not in`
  or `is not` the same: 23 units, about 24 KiB a level (about 1.07 KiB a unit); a binary operator
  around parentheses, `x | (x | (...))`, costs 20 units and 23.2 KiB (1188 bytes a unit). A level of `-`, `not`, `**` or a conditional
  expression costs 2 units and 1.44 to 1.92 KiB (736 to 984 bytes a unit). In release a
  parenthesized level costs 7.2 to 7.4 KiB (387 to 400 bytes a unit). The deepest accepted
  input needs at most 980 KiB of stack in debug (nested calls `f(f(...))`, 45 levels, the costliest
  accepted shape; `f(*f(*...))` 40 levels and `f(a=f(a=...))` 38 need 960 KiB, 38 parentheses about
  880 KiB) and 308 KiB in release. Nesting calls puts `arguments`, `args`, `kwargs` and the keyword
  rules on the cycle, about 1.2 KiB a budget unit against 1.1 for parentheses, which is why
  `MAX_DEPTH` went from 832 to 800: at 832 `f(a=f(a=...))` needed 1025 KiB, more than half of a
  2 MiB thread. So 38 nested
  parentheses are accepted, where CPython 3.14 accepts 200, 36 nested `yield` expressions, 35 nested comparisons (36 are
  refused; with the cap lifted a debug build fits 87 on a 2 MiB thread), and 388 nested unary operators. With
  the cap lifted and a 2 MiB spawned thread, a debug build overflows at 92 nested parentheses
  (91 fit) and at 1200 nested unary minus (1100 fit), a release build fits 200 parentheses (the
  lexer's own limit) and 1000 unary minus but not 3000; one parenthesis costs 20 units of depth,
  so no cap keeps more than half of a debug test thread free and accepts more than about 47. The
  tests in `parser.rs` run on default test threads; re-measure when a rule joins a cycle.
  Lambdas (Batch 36) put `lambdef`, `lambda_params`, `lambda_parameters`, the parameter rules and
  `default` on the cycle through the default values. Smallest stack that does not overflow at 800, in KiB
  (deepest accepted levels): `lambda: lambda: ...` 388: 705; `lambda x=lambda x=...: x: x` 110 and
  `lambda *, x=` 110: 753 and 721; `lambda a, /, x=` 129: 801; `(lambda: (lambda: ...` 35: 849;
  `f(lambda: f(lambda: ...` 40: 929; `f(a=lambda: ...` 35: 945; `x | (lambda: ` 35: 881; `x < (lambda x=` 26:
  817. The worst of the lambda shapes is 945 (the parser's worst stays `f(f(...))`), within the 1024 KiB half of a 2 MiB thread, so `MAX_DEPTH` and the 38
  parentheses are unchanged; the tests pin seven shapes (not `x | (lambda: ` and `x < (lambda x=`).
  Measured at 800 on a spawned thread, smallest stack that does not overflow, in KiB (deepest
  accepted levels): `f(f(...))` 45 and `f(x)(f(x)(...` 45: 963 (966 after the string rules); `f(*` 40, `f(**` 38, `f(a=` 38: 947;
  `x[x[...` 43: 932; `x | (` 38: 885; parentheses 38 and `x < (` 35: 870; `{**` 55: 870; `[` 36:
  823; `{1: ` 36 and `{`: 854; `[x for x in [` 19: 839; `f(x for x in ` 45: 947; the worst is 966, 1082 KiB free. The tests pin 45 calls,
  38 `**`, 36 lists, 36 dicts and 55 `**` dicts. F-string nesting `f"{f"{...}"}"` accepts 32 levels
  (806 to 870 KiB), 28 with a format specification, 16 to 18 around calls, lists, parentheses,
  `yield`, `x | (`, `x < (` and `'a' "a" f'{...` (822 to 870 KiB); `MAX_DEPTH` is unchanged and the
  tests pin them. T-string nesting `t"{t"{...}"}"` accepts 32 levels (865 KiB), 28 with a format
  specification (`t"{x:{...}}"`), 16 to 18 around calls, lists, parentheses, `yield`, `x | (`,
  `x < (` and `f'a' f'{...`; the worst case is still `f(f(...))` at 45 levels, 961 KiB, so
  `MAX_DEPTH` is unchanged (`deepest_accepted_tstring_chains_fit_a_default_thread` pins them).
  Targets (Batch 40) put `t_primary` (left-recursive, memoised), `target_with_star_atom`, `single_target`,
  `single_subscript_attribute_target`, `del_target` (memoised), `del_t_atom` and `del_targets` on the cycle,
  `t_primary` through `atom`, `genexp`, `arguments` and `slices`. Accepted levels on a spawned debug
  thread: `[0 for f(f(...)).a in y]` 45 and `[0 for a[a[...]].b in y]` 42, `f(*` 40, `f(**` 38, `f(a=` 38,
  `a[1:` 42 and `f(lambda: ` 40 inside a target, `(a.b, (a.b, ...` and `[a.b, ...` 36, parentheses 38 and
  `[` 36 in a comprehension target (192 and 199 before `t_primary` was real); `del`: `f(f(...)).a` 46,
  `a[a[...]]` 44, parentheses 39, `[` 37, `(a.b, ...` and `[a.b, ...` 37; `single_target` parentheses 39 and
  `f(f(...)).a` 46. The worst shape is `f(f(...)).a` at 961 KiB, within the 1024 KiB half, so `MAX_DEPTH`
  stays 800 (`deepest_accepted_target_and_comprehension_chains_fit_a_default_thread` and
  `deepest_accepted_single_and_del_target_chains_fit_a_default_thread` pin them; release not re-measured).
  Assignments (Batch 42) try the targets before the expression, so the attempt at a target fills the memo of
  `t_primary`, `atom` and the rules under them at a shallower budget and the expression path reuses it: the
  statement-level counts of the shapes above are one or two higher than the figures of Batch 40 (parentheses 40,
  `f(` 46, `[` 37, `a[` 43, `f(a=` 39, `f(*` 41, comprehension 43), and `deepest_accepted_assignment_chains_fit_a_default_thread`
  pins the assignment shapes (`a: (` and `a += (` and `return (` 38, `a: f(` and `return f(` 45, `a = x ** ` 387). The worst shapes,
  `f(f(...)).a = 1` and `f(a=f(a=...)).b = 1`, need 950 to 1000 KiB of debug stack (850 fails, 1000 passes),
  under the 1024 KiB half, so `MAX_DEPTH` stays 800; release not re-measured.
  The import rules (Batch 46) add no cycle beyond `dotted_name`'s own left recursion, which reads a `NAME`
  at each round: `from a import (b, c, ...)` and the gathers are flat, so the deepest accepted input is
  still that of the statement paths above.
  The simple statements (Batch 44: `del`, `assert`, `yield`, `global`, `nonlocal`, `type`) add no cycle: the deepest accepted input of each new shape needs at most 961 KiB of debug stack, the figure of `f(f(...)).a = 1`.
  Time of a refused input (`f(f(...x...)) +`, or an error inside the innermost call, with
  `*`, `**`, `a=`, `a, b=`, `[f(` and `{1: f(` nesting) grows linearly with the depth: at 36 levels
  25 to 100 microseconds in release and 0.2 to 0.9 ms in debug, so `arguments` needs no memo
  entry; `primary` is memoised and the only caller.

### Strings

- `string`, `strings`, `fstring`, `fstring_middle`, `fstring_replacement_field`,
  `fstring_conversion`, `fstring_full_format_spec`, `fstring_format_spec` and `annotated_rhs` are
  written in full, and so are the six `tstring` rules (`tstring`, `tstring_middle`,
  `tstring_replacement_field`, `tstring_full_format_spec`, `tstring_format_spec`,
  `tstring_format_spec_replacement_field`); `strings`' third alternative repeats `tstring` and
  calls `_PyPegen_concatenate_tstrings` (`template_strings`, `concatenate_tstrings`). `strings`
  memoises the complete run, including any repeated `tstring` calls. With more than 32 units
  left after descending, a single plain string goes directly to `parse_string`. An adjacent
  plain string or f-string still requires the full run. A t-string replacement field
  stores an `Interpolation` with `value`, `str`, `conversion` and `format_spec`. Its `str`
  range starts immediately after `{` and ends at the start of the first token after
  `annotated_rhs` (`=`, `!`, `:` or `}`). This preserves trailing whitespace as in
  [CPython 3.14.10](https://docs.python.org/3.14/whatsnew/changelog.html) (gh-154719).
  In `t"{x = }"`, `str` spans bytes 3..5 and the separate debug constant spans 3..7.
  An f-string field uses a `FormattedValue`. A t-string is a
  `TemplateStr` of `Constant` and `Interpolation` values, and a `strings` run of t-strings is one
  `TemplateStr` that concatenates the parts. The format specification of an interpolation is a
  `JoinedStr`, except that a specification holding a single text piece with an escape such as
  `{x:\N{DIGIT ONE}a}` is a bare `Constant`, as in CPython. `Means` checks an `Interpolation`'s
  value, conversion and specification. `parse_tstring_replacement_field_text` proves
  the stored `str` range at the rule's return, including the interpolation inside a debug
  `JoinedStr`. This is a byte range proof. Decoding the text is separate. The f-string version
  `f"{x:\N{DIGIT ONE}a}"` still gives a `JoinedStr` where CPython gives a bare `Constant` (Known
  differences). Every
  rule returns a `NodeId`: `fstring_conversion` the `Name` node of the conversion character,
  `fstring_full_format_spec` the `JoinedStr` of the specification (CPython's
  `ResultTokenWithMetadata` only adds the text of the debug expression, which is a range here).
- Contents are never decoded: a `Constant` is its token range (`Literal` with kind `Str` or
  `Bytes` from the prefix; `kind` holds the one-byte range of a lowercase `u` prefix). What the
  ports need from the text is whether a decoded piece is empty: a piece is empty when it holds
  only backslashes each followed by a line end (`\n`, `\r\n` or `\r`) in a non-raw string.
- `action.rs` reads the arena back: `shape_of` (a `Constant`, a `JoinedStr` with its `NodeList`,
  or other), `list_items`, and `widen`. The latter reconstructs a `usize` from the four little-endian
  bytes of a `u32` because `usize::try_from(u32)` has no model in the Aeneas library. The memo
  table uses the same conversion. `widen_exact` proves that the value is preserved.
- `_PyPegen_formatted_value`: a field is a `FormattedValue` from `{` to `}`. `conversion` is the
  ASCII value of the normalized conversion letter, `114` for a debug field without conversion or specification,
  and `u32::MAX` for none (CPython's -1; `examples/tree.rs` prints it as `-1`). A debug field
  (`{x=}`) builds the two-value `JoinedStr` of CPython (the text `Constant`, which starts after
  `{` and ends at the `!`, the `:` or the `}`, then the `FormattedValue`), which the callers
  flatten (`node_values`).
- `fstring` (`_PyPegen_joined_str`) flattens debug pairs and drops a middle `Constant` whose
  decoded text is empty (raw-ness from the prefix of the `FstringStart`). A middle that ends in
  line continuations loses them from its range (`trimmed_range`) when they follow a piece end,
  because CPython splits its middle tokens after each `{{`, after each `}}` and after the `}` that
  closes a `\N{...}` escape (not in a raw string, where `\N` is no escape and `{`, `}` are plain
  braces), and drops the empty last piece: `f"\N{DIGIT ONE}\<newline>"` has the `Constant` of
  `\N{DIGIT ONE}` only. `last_pair_end` finds that last piece end (`pair_step`: a doubled brace or
  a `}` closing a name sets it); when the text after it is empty the range ends there, otherwise
  the range stays whole. The scan matches `python3.14` on random strings with escapes, `\N{..}`,
  doubled braces, line continuations and fields (checked by a throwaway differential generator,
  no mismatch in about 26000 inputs python accepts).
- The string actions in `lean/Spec/Actions.lean` (`escapeEnd`, `lastPairLoop`, `trimmedRange`,
  `nodeValues` and the rest of the string folding) are literal ports of the Rust helpers, a declared
  mirror like the executable mirrors of the Lexical specification: the specification does not
  describe constant ranges independently of the Rust, so `parse_strings_spec` and the other string
  theorems certify a change of representation there. The check against CPython is the differential
  testing with `ast.parse` (`make ast` and the random runs), not a proof.
- `parse_strings_spec` is proved against the real rules: `template_strings` really repeats
  `parse_tstring` (`template_strings_alt`, `repeat_tstring_loop_step`, in `StringsTemplate.lean` and
  `TstringPlusLoop.lean`) and `concatenate_tstrings_content` (`TstringConcat.lean`) gives the node
  against `Spec.concatenateTemplates`, so `strings` takes `RuleSpec .tstring` like its other callees.
  Both full format rules call `format_raw` to find the prefix of the string enclosing the colon.
  The parser starts with an empty index. For a format colon in the first 64 tokens,
  or one whose nearest string delimiter in the previous 63 tokens is an opener,
  `enclosing_raw` can find the prefix with a short backward scan. Otherwise
  `prepare_format` builds the index once with `string_openers`. Each entry is one past
  the innermost open string's start, or zero outside strings. A closing delimiter restores
  the entry at its start. `StringOpeners.lean` proves
  the two paths agree with the same specification. `strings`
  (`_PyPegen_concatenate_strings`) concatenates plain strings into one `Constant` over all the
  parts, and with an f-string part flattens every part and folds each run of adjacent constants,
  empty plain ones included, into one `Constant` from the start of the first to the end of the
  last; a run that is all empty vanishes, a single constant is kept as it is.
- What CPython refuses in the actions of the string rules is refused by the check pass, not by the
  rules (Check pass): mixing bytes and text literals, an invalid conversion character (`!z`,
  `!rs`) or a space between `!` and it, and the escape errors of string decoding (`'\x'`,
  `b'\x1'`, `'\U00110000'`). The specification of the rules cannot express a failing action, so
  the rules accept these and a Rust refusal inside them would make the proofs false.

### Check pass

`crates/seedbed_python/src/check.rs` holds `check(source,
tokens, tree)` and `parse_checked(source, tokens)`, which parses and checks with the
tokens passed unfiltered (`check` skips `Comment`, `NonLogicalNewline` and `ByteOrderMark` itself,
as `significant_tokens` does). Both are exported from `lib.rs`; `examples/tree.rs` calls
`parse_checked`, so `make ast` and `make corpus-ast` exercise the pass. An error is
`InvalidSyntax { offset }` at the start of the offending token or node; the offset is best effort
and not part of any theorem. The pass is part of the verified crate: it follows the extra rules of
verified crates, one small function per step, one loop per function, no recursion, and every
function is translated and proved.

The first four checks share a single walk over the tokens in `check_stream`. If it fails,
`check_tokens` runs the four individual checks in priority order to return the same error
and byte offset as before. `CheckStream.lean` proves that success implies all four
individual checks succeed. The last check skips the reachability walk when the arena
contains no pattern nodes. `CheckComplexMain.lean` proves that this case is safe.
The public `check` inspects the supplied tree for patterns. In `parse_checked` the parser
records a flag as it appends nodes, so the common case needs no scan. The flag stays
private to this parse. `Grow.preserve` maintains the invariant that a false flag implies
the absence of pattern nodes, including in speculative parts of the arena.

The six checks in error priority order are as follows.

1. `check_mixed_bytes` (`CheckError.mixedBytes`): two adjacent significant tokens X then Y with X
   in `String`, `FstringEnd`, `TstringEnd` and Y in `String`, `FstringStart`, `TstringStart`
   whose bytes-ness differs. A `String` token is a bytes literal when its prefix holds `b` or `B`;
   the f-string and t-string tokens are text. Adjacent such tokens are always one `strings` run,
   so this is `_PyPegen_concatenate_strings`' refusal (`'a' b'b'`, `b'a' f'{x}'`), inside
   patterns, mapping keys and nested fields too.
2. `check_conversions` (`conversion`): every `Exclamation` token (the lexer emits it only inside a
   field) must be followed with no gap by a `Name` token of exactly one character whose NFKC
   form is `s`, `r` or `a`. `conversion_letter` returns the letter and its original UTF-8 width.
   The parser uses the letter for the tree and the check compares the width with the whole name.
   The fixtures cover all 50 non-ASCII identifier characters that normalize to these letters in
   Python 3.14.10. For example, `f'{x!ｒ}'` has conversion 114. `f'{x!é}'`, `f'{x! r}'` and
   `t'{x!ｒs}'` are refused.
3. `check_escapes` (`escape`): the source bytes of every non-raw `String`, `FstringMiddle` and
   `TstringMiddle` token, with no decoding. A backslash hides the next byte (`\\x` is fine). In a
   str, `\x` needs 2 hex digits, `\u` 4, `\U` 8 with a value at most `0x10FFFF`, and `\N` must be
   followed by a Unicode character name or alias in braces. In bytes only `\x` is checked. The
   raw-ness of a middle comes from the prefix of the enclosing `FstringStart` or `TstringStart`,
   kept on a stack of flags with a depth index (`Nest`, no `Vec::pop`).
   `tools/unicode_names.py` combines the pinned Python name database, the two ranges of
   algorithmic Tangut names and Unicode 16.0.0 [NameAliases.txt](https://www.unicode.org/Public/16.0.0/ucd/NameAliases.txt).
   The test enumerates every accepting path of the resulting automaton and checks all 155,475
   lowercased spellings against the Unicode escape decoder. Named sequences are excluded.
   `tools/gen_unicode_names.py` packs five 25-bit transitions per word in 128 pages. States with
   identical continuations share an entry. Each state owns a distinct base offset, and the low byte
   of the entry at base plus input must match the uppercased byte. A missing edge returns zero.
   `Spec.UnicodeName` reads the translated pages. The proofs cover the lookup and scan for arbitrary
   spans. The equality between the table's language and the Python database is tested at generation time.
4. `check_int_digits` (`intTooLong`): a `Number` token that is a decimal integer (only digits and
   single underscores) with more than 4300 digits, underscores not counted. A number starting
   with `0` is exempt. All-zero integers are unlimited, and CPython 3.14.10 reads a nonzero
   decimal such as `09` in `x if 09else y` as a float. A token spanning at most 4300 bytes
   cannot exceed that many digits, so only longer tokens need a digit scan.
5. `check_future_imports` (`futureFeature`, a tree check): walks from `tree.root` to the `Module`
   body prefix CPython's future scan reads (an optional leading docstring statement, an `Expr` of
   a str `Constant`, then consecutive `ImportFrom` statements). For a level-zero import from
   `__future__`, each imported name must match one of the ten features. The check reads the
   module and imported names through their source spans. It compares ASCII bytes directly.
   For other names it maps the Unicode identifier characters that can normalize to part of a
   recognized spelling, including the two-letter expansions `iv`, `vi` and `st`. The target of
   an `as` clause has no effect on the check.
6. `check_complex_parts` (`complexPart`, a tree check): a `MatchValue`, and each key of a
   `MatchMapping`, whose value is a `BinOp` with `Add` or `Sub` must have a real left part (a
   number that is not imaginary, or a `USub` of one) and an imaginary right part. Imaginary-ness is
   read from the source bytes of the number's span (last byte `j` or `J`, as `number_kind` does),
   because `Spec.Node` does not carry the kind of a number. These are `_PyPegen_ensure_real` and
   `_PyPegen_ensure_imaginary`; `case 1 + 2:` and `case 1j + 2j:` are refused.

Reachability. The arena holds nodes of failed alternatives and nodes shared by several parents, and
the ids of the nodes of a finished tree are not ordered along the tree in `Means`, so a flat loop
over `tree.nodes` is not a walk of the tree and a single downward scan by id is not sound.
`check_future_imports` therefore walks from the root to the module body directly, with no loop
over the arena. `check_complex_parts` is an order-independent marking sweep: it marks the root,
then repeats a scan of all ids that marks the children of every marked statement, handler, case or
pattern node (only statements and patterns are entered; a `MatchValue` or a mapping key reads its
own value node directly) until the number of marks does not change, and checks each marked pattern
node. The result does not depend on the order of the ids, and the loop stops because the count is
bounded by the arena length. The specification walks the tree structurally (`complexBad`), so the
proof shows that the marked nodes are exactly those the walk reaches.

Specification. `lean/Spec/Checks.lean` (293 lines) defines `Spec.CheckError` (the six constructors,
no offsets), one small function per check under `Spec.Check` (`mixedAt`, `conversionAt`,
`escapeAt`, `intAt` over the significant token list and the source bytes; `futureBad` and
`complexBad` over a `Node`), the propositions `Spec.mixedBytes`, `conversion`, `escape`,
`intTooLong`, `futureFeature` and `complexPart`, and `Spec.check src toks node : Option
CheckError`, which gives the first refusal in the order above and `none` when the file passes. The
checks are read from the source bytes, with the zero padding of `byte_at` on both sides. 186
checks are in `lean/Spec/CheckExamples.lean`,
`CheckExamplesEscape.lean`, `CheckExamplesFuture.lean` and `CheckExamplesComplex.lean`, checked by
`decide +kernel`.

Theorems, in `lean/Proofs/Check*.lean` and `theorems.txt`:

- `check_mixed_bytes_correct`, `check_conversions_correct`, `check_escapes_correct`,
  `check_int_digits_correct`, `check_future_imports_correct` and `check_complex_parts_correct`: the
  function returns `Ok` exactly when the specification's proposition on the significant tokens (or
  the tree) is false, and every `Err` is an `InvalidSyntax`.
- `check_correct`: for a tree that `Means` a `.module ns`, `check` refuses exactly when
  `Spec.check` on that module is not `none`.
- `CheckedAgrees` and `parse_checked_correct`: `parse_checked` returns, an `Ok` tree is
  `FileAgrees`' `Ok` conjunct with `Spec.check .. (.module ns) = none`, an `InvalidSyntax` is
  either `FileAgrees`' refusal or a match of `file` whose `Spec.check` is not `none`, and
  `TooDeep` and `TooLarge` read as in `FileAgrees`. Same hypotheses as `parse_file_correct`.
- `tokenize_then_parse_checked_correct`: `tokenize_correct`'s statement for the first stage and
  `CheckedAgrees` for the second, with the hypotheses of `tokenize_then_parse_correct`.

`parse_file_correct`, `tokenize_then_parse_correct`, `parse_file_no_too_deep` and every other theorem
about `parse` are unchanged and add no hypothesis.

Left as documented differences, none of which the pass can refuse:

- `barry_as_FLUFL`: `from __future__ import barry_as_FLUFL` is accepted as a feature, but it does
  not switch the `<>` check; `<>` stays refused and `!=` stays accepted. seedbed does not support
  `barry_as_FLUFL` by design.
- Everything only `compile` refuses, which `ast.parse` accepts: duplicate parameter names, several
  starred names in a sequence pattern (`case [*a, *b]`), duplicate mapping keys, repeated class
  pattern keywords, a non-literal mapping key, a star import inside a function or class, a
  `__future__` import after other statements and the other symbol table errors.
- A literal source that starts with U+FEFF as a character is read as a byte order mark by seedbed
  when it is given as bytes, where `ast.parse` of a `str` refuses it: a harness difference, not a
  difference of the pass.

### Tree

- `tree.rs` is generated by `tools/gen_tree.py` from `crates/seedbed_python/grammar/Python.asdl`
  (CPython 3.14) and formatted with `rustfmt`; never edit it by hand. `make generate` rewrites it
  and `make generated` fails when it is stale.
- Each ASDL sum type with fields is an enum (`Mod`, `Stmt`, `Expr`, `ExceptHandler`, `Pattern`,
  `TypeIgnore`, `TypeParam`) with one struct-like variant per constructor; each product type is a
  struct (`Comprehension`, `Arguments`, `Arg`, `Keyword`, `Alias`, `WithItem`, `MatchCase`).
  `NodeKind` has one variant per such type wrapping it, so a node is
  `NodeKind::Expr(Expr::BinOp { .. })`. That is 74 constructors with fields and 7 products, 81
  node kinds. Grouping by ASDL type keeps every `match` small (at most 27 arms per level), in the
  Rust and in the Lean proofs, where `cases` on a node kind gives 14 goals, then one more `cases`
  on the group that matters. The five enumerations `expr_context`, `boolop`, `operator`,
  `unaryop`, `cmpop` are plain enums (`ExprContext`, `BoolOperator`, `Operator`,
  `UnaryOperator`, `CmpOperator`).
- An `Alias` is one node with a position: `name` is a `TextRange`, for `import a . b` the range from
  the start of `a` to the end of `b` (whitespace and backslash joinings between the names are inside
  it), and `asname` the `TextRange` of the name after `as`. `from ... import *` is an `Alias` whose
  `name` is the range of the `*` token and `asname` is `None`. `dotted_name` returns an `Expr::Name`
  node whose `id` and range are that range, as CPython's `expr_ty`; `dotted_as_name` and
  `import_from` read the range from the node and keep no other text. `ImportFrom.level` is always
  `Some`: the number of dots, a `Dot` token counting 1 and an `Ellipsis` token 3. The tree example
  prints identifiers without whitespace and backslashes, which no identifier holds, so `a . b`
  prints as `a.b`, the name CPython builds.
- Field types: a child node is a `NodeId`, `T?` is an `Option`, `identifier` is the `TextRange`
  of the name, `constant` and `string` are a `Literal` (the `TextRange` of the literal and a
  `LiteralKind`: int, float, complex, str, bytes, true, false, none, ellipsis), `int` is a `u32`.
  A sequence is a `start` and `len` (`u32`) into one shared vector of the `Tree`: `expr*` and the
  other node sequences a `NodeList` into `lists`, `expr?*` an `OptionalNodeList` into
  `optional_lists`, `identifier*` an `IdentifierList` into `identifiers`, `cmpop*` a
  `CmpOperatorList` into `cmp_operators`.
- `Node` is a `NodeKind` and a `TextRange`; every node has a range, also the kinds without
  position attributes in the ASDL (`Module`, `comprehension`, `arguments`, `withitem`,
  `match_case`, `type_ignore`). `Tree` holds `nodes`, the four shared vectors and `root`;
  `Tree::push` and `push_list`, `push_optional_list`, `push_identifiers`, `push_cmp_operators`
  append and return the id or the list, or `TooLarge` when a vector outgrows `u32`. The parser
  builds into `state.arena`, a `Tree`, and `parse` returns it with `root` set.
- The push functions stay `pub`, as the rest of the tree API.
- `NodeKind::has_position` is generated from the ASDL: true for the types with position
  attributes (`stmt`, `expr`, `excepthandler`, `arg`, `keyword`, `alias`, `pattern`,
  `type_param`). `make ast` prints a range only for those.
- The tree types are `pub` and re-exported from `lib.rs`: the tree is the crate's output and the
  rules built on top match on every kind, so no lint is suppressed. List them in `lib.rs` when the
  ASDL gains a type (`unreachable_pub` fails otherwise).
- Refer to nodes by `NodeId(u32)`, never a bare `usize` or `u32`. Node kinds are matched
  exhaustively; there are no visitor traits, a traversal is a plain function over the tree.
- A `Number` token becomes a `Constant` whose kind `number_kind` in `parser/action.rs` reads from
  the source: complex when it ends in `j` or `J`, int after a `0x`, `0o` or `0b` prefix, float when
  it holds `.`, `e` or `E`, int otherwise. `Expr::Name` carries its own range as `id`.
- Assignment targets are built in `Store` context from the start: `star_atom`, `star_target`,
  `target_with_star_atom` and `star_targets` create the `Name`, `Starred`, `Tuple`, `List`,
  `Attribute` and `Subscript` nodes with `Store` and port no `_PyPegen_set_expr_context`. CPython
  applies that rewrite only to nodes that these same rules have already built in `Store`
  (`star_atom`'s `(a)` and `NAME`, `star_target`'s operand), so it is the identity there, and
  the actions in `lean/Spec/Actions.lean` build `Store` nodes the same way. A parenthesised
  target `(a)` is the inner node unchanged, its range without the parentheses, as in CPython.

### Coding style inside the core

- Work on `&[u8]` with an index. Decode UTF-8 only where the grammar needs it.
- Prefer `while` with an index over iterator adaptors.
- Functions are named `lex_<thing>` in the lexer and `parse_<grammar rule>` in the parser.
- Indexing and integer arithmetic can still panic in Rust. Each such site is a proof obligation in
  Lean, so keep them few and obviously in range.

## Rules

Follow [the rules plan](plans/2026-12-23-rules.md). Its batches fill the crates below in, and
`crates/seedbed_rules/pending.txt` lists the rules that have an inventory row and are still to be
written; it is empty when every one is registered.

```text
crates/
  seedbed_python/            verified core
  seedbed_python_ast/        syntax view of one file
  seedbed_python_semantic/   scopes, bindings, qualified names of one file
  seedbed_project/           files, roles, config, modules, import graph, cross-file index
  seedbed_rules/             Rule, Diagnostic, registry, every rule
  seedbed_cli/               the `seedbed` binary and the library entry for project binaries
```

A crate may depend only on crates above it in this list. `toml` and `ignore` are dependencies of
`seedbed_project` alone, with only the features it needs. `toml` is built without `serde`, so
config is read through `toml::de::DeTable`, which also keeps the span of each value.

The five crates built on the core are not verified: no Lean specification, no proof, no translation.
`std`, dependencies, closures, iterators, traits and nested loops are allowed there. Rules for
every crate still applies in full, including the ban on comments that `tools/check_core.py` checks
in every crate. `clippy.toml` is shared too, so `Cell`, `RefCell`, `Rc`, `Arc` and the listed
atomics stay disallowed. Do not change `crates/seedbed_python/src` or `lean/` for the sake of a rule.

Each rule is one declaration (kebab-case name, summary, advice, origin, exempt roles, check
function) in one registry, with a test that fails when a declared rule is not registered.

Decided by Vlad on 2026-12-23:

- Python only for now. The plan covers the house checks, the ruff and pylint equivalents and the
  import contracts of sisif, kos and helmut.
- Rules live in unverified crates.
- One rule set for every project, with little to no customisation per rule. Drifted copies are
  unified into one definition, and no setting reproduces one project's variant.
- Project-specific checks are made general where that makes sense. The rest are written in Rust or
  a small DSL. No check stays a Python script, except the parts that read `.ts`, `.tsx` or
  `index.html`, which stay where they are until seedbed reads those languages.
- ruff, tree-sitter and `attic/` are never used as a parser. ruff, pylint, vulture and
  import-linter are test oracles, run as programs by `tools/rules/` only.

Vlad confirmed the plan's recommendations for its decisions D1 to D13 on 2026-12-24:

- D1: no inline suppressions. An exception is an allow table entry with a reason in
  `pyproject.toml`, or a baseline entry.
- D2: one set of limits, sisif's: cyclomatic 5, branches 4, returns 4, statements 15, nesting 1,
  cognitive 15, function 40 lines and 8 locals, file 999 lines.
- D3: a leading underscore on a parameter is allowed.
- D4: `classes` follows sisif: bases resolved through imports, exactly one kind per class, no
  behaviour on a data class, framework base lists built in.
- D5: `vocabulary` follows sisif, with the words derived from every `StrEnum` and `TextChoices`
  subclass in the project.
- D6: the only dependencies are `toml` and `ignore`. Threads come from `std::thread::scope`.
- D7: a project writes its own rule in Rust, in a small crate that depends on `seedbed_rules` and
  `seedbed_cli` alone and builds its own binary (see A project's own rules). No DSL now.
- D8: `ruff format`, `mypy` and import sorting (`I001`, `I002`) are out of the plan.
- D9: a file's role comes from its path, and the roles exempt from a rule are part of its
  declaration. No per-file ignores.
- D10: the baseline is kept, with the semantics of the seedbed skill.
- D11: autofix comes after detection matches, in its own phase.
- D12: kos's `egress_proxy` is not a lint and becomes a test in kos.
- D13: `tool_calls` follows sisif: any process start outside the modules listed in
  `[tool.seedbed.owners] processes` is a finding.

Vlad's answers at Gate A (2026-12-24) and Gate B (2026-12-25), after the counts on the three
projects:

- A file gets the test role from the path patterns in `[tool.seedbed] tests`, never from its name
  alone.
- `indirection`: an entry function and all its single-use helpers together score at most 15.
- `vocabulary` stays as D5 says. A project records what it already has in its baseline.
- `route-modules` allows functions that build a message in `messages.py`.
- `shared-fan-in`: a test file is not a reader.
- `secret-registration` uses helmut's credential pattern, in which any field ending in `_key` is a
  credential. kos's `clerk_publishable_key`, `clerk_jwt_key` and `posthog_key` are findings, and a
  key that is public by nature gets an allow entry that says so.
- `sync-in-async` keeps reporting `asyncio.to_thread`. A project lists those calls in its allow
  table, each with a reason.
- `unused` skips tests, and `sync-in-async` reports only `TestClient` there.
- sisif gets `requires-python = ">=3.11"` when it switches. seedbed assumes no default version: a
  project without one is a finding of `banned-imports`.

### Rule template

A house rule is one file under `crates/seedbed_rules/src/house/`, one constant in the `RULES` of
`house.rs` and one fixture folder. Each group owns its `RULES`, and `registry.rs` joins them. This is `nesting.rs`, whole:

```rust
use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const MAX_DEPTH: usize = 1;

pub(crate) const NESTING: Rule = Rule {
    name: "nesting",
    summary: "control flow nested more than one level inside a function",
    advice: "flatten with early returns, continue or helpers",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        check_function(file, function, found);
    }
}

fn check_function(file: &FileContext<'_>, function: NodeId, found: &mut Diagnostics) {
    let name = file.ast.function_name(function).unwrap_or_default();
    for node in too_deep(file.ast, function) {
        let message = format!("control flow nested deeper than {MAX_DEPTH} in {name}");
        let subject = file.ast.dotted_name(function).unwrap_or_default();
        found.push_named(file, node, &subject, message);
    }
}

pub(crate) fn too_deep(ast: &Ast, function: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![(function, 0)];
    while let Some((parent, depth)) = waiting.pop() {
        for child in ast.children(parent) {
            if ast.opens_scope(child) {
                continue;
            }
            let level = level_of(ast, parent, child, depth);
            if level > depth && level > MAX_DEPTH {
                found.push(child);
            }
            waiting.push((child, level));
        }
    }
    found
}

fn level_of(ast: &Ast, parent: NodeId, child: NodeId, depth: usize) -> usize {
    if is_control(ast.kind(child)) && !ast.is_sole_orelse_if(parent, child) {
        return depth + 1;
    }
    depth
}

fn is_control(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(
            Stmt::If { .. }
                | Stmt::For { .. }
                | Stmt::AsyncFor { .. }
                | Stmt::While { .. }
                | Stmt::Try { .. }
                | Stmt::TryStar { .. }
                | Stmt::With { .. }
                | Stmt::AsyncWith { .. }
                | Stmt::Match { .. }
        )
    )
}
```

- A rule never recurses over children: a sum of 50,000 terms is a tree 50,000 nodes deep, and
  recursion would overflow the stack. Keep a `waiting` stack, as above, or loop over
  `file.ast.nodes()`. `every_rule_survives_a_tree_fifty_thousand_nodes_deep` in `tests/run.rs`
  runs every registered rule on such a tree.
- Ask for the nodes of a kind instead of walking the file: `file.ast.of_kind(NodeType::Call)`, or
  `file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom])`, both in depth-first order. On all of
  sisif a walk costs a rule about 2.8 ms and one kind 0.13 ms.
- `file.semantic.callee(file.ast, call)` is the qualified name of what a call calls, computed once per
  file for all rules. `qualified_name` computes its answer again each time.
- `Check::File` sees one file, `Check::Project` all of them after the last file is read, and
  `Check::Refused` a file that does not parse. Project rules need every file: a partial run
  (`seedbed check <path>`) skips them, and so does a run in which a file is refused. Such a run says
  so on the error stream, keeps their baseline counts and does not report their allow entries as
  stale. `baseline` does not record them then. A run over named paths that together name every
  root is a full run, not a partial one.
- `Check::FileAndProject { file, project }` is one rule with a part for each, as `process-starts`.
  The file part always runs. The project part runs when a `Check::Project` would, and reports only
  with `push_path` on paths that are not Python files, such as `pyproject.toml`. When it is
  skipped, the counts of those paths are kept, and only allow entries about a file that was read
  are reported as stale. `baseline` records what the file part found.
- A `ProjectContext` holds the parsed `files`, the cross-file `index`, the `config`, the project's
  `root`, from which `ModuleRoots::new(root, config)` names modules, and the `tree`, the one walk of
  its folders. A rule that needs other files asks the `tree`; it never walks the folders itself. A
  partial run walks the source roots only (`SourceTree`) and builds no `ProjectContext`.
- `exempt_roles` is the only way to leave files out. `Diagnostics` drops a finding in such a file, so
  the check does not test the role.
- `push` reports a node. `push_named` also gives the finding a subject, such as the name of a
  function, so that an allow entry can name it. For a function or a class, pass
  `file.ast.dotted_name(node)`, which gives `Outer.method` or `outer.inner`, and for any other node
  `file.ast.enclosing_dotted_name(node)`, `None` at module level, so that two definitions of one
  name do not share an entry. `push_range` reports a range that is not a node, and
  `push_range_named` such a range with a subject, for example inside a quoted annotation. A comment
  is a token: its subject is the function or class `file.ast.definitions().innermost(offset)` gives,
  each running from its first decorator to the end of its last line.
- A project check takes `ProjectDiagnostics`, which has every method of `Diagnostics` and also
  `push_path`; file and refused checks cannot call it.
- `push_path` reports on a path relative to the project that is not a parsed file, such as a config
  file or a template, at a line and column or at line 0 for the whole file. No role exempts such a
  path; if it names a file of the run, that file's role applies as to any finding. Allow entries by
  path and the baseline apply.
- A message that names a line or holds a measurement is built with `Message`, not `format!`:
  `.line(" from line ", line)`, `.above_maximum(count)`, `.below_minimum(count)`. The printed text is
  the same. The baseline leaves the line and the text before it (the first argument) out of its key,
  and a finding passes when the same message was recorded with an equal or worse measurement. Several
  of one shape in a file are matched by size. A local run lowers the recorded value; with `CI` set, a
  recorded value worse than the found one fails. A shape with a new finding keeps its whole record.
- An allow entry is `"<path>" = "<reason>"` or `"<path>::<subject>" = "<reason>"` (the subject of
  a function or class is its dotted name, `path::Dotted.name`) under
  `[tool.seedbed.allow.<rule>]`. The first form excuses the findings of that rule in that file that
  were pushed without a subject, the second those pushed with that subject, and neither excuses the
  other's. An entry without a reason, or one that excuses nothing in a full run, is itself a finding.
  A bare path entry beside findings that have a subject is told to name one, as `<path>::<name>`.
  An entry names a dotted name and covers every definition in the file that carries it, such as a
  property getter and its setter, or the two branches of an `if`.
- The findings of a refused file cannot be allowed or recorded. An entry under
  `[tool.seedbed.allow.syntax-error]` excuses nothing and is itself a finding.
- `enclosing_function` and `enclosing_class` are lexical: the decorators, defaults and annotations
  of a function belong to that function, although they run outside it. Where code runs is a
  question for `seedbed_python_semantic`.
- Names are compared after NFKC, as Python reads them: `ﬁ` and `fi` are one name to every rule. Get a
  name from `Ast::identifier`.
- `cognitive-complexity` does not score `and` or `or` in a match guard, as its reference does not.
- `measures.rs` counts statements, branches, returns and paths as ruff does for `PLR0915`, `PLR0912`,
  `PLR0911` and `C901`, with the limits of D2. A rule about the size of a function uses these.
- `indirection` reports the call of the second helper and names that helper as the subject:
  `"path::helper" = "<reason>"` keeps it apart.
  It measures the merged function: the lines of the replaced call statement are given back, and a
  parameter whose argument is not a plain name or a constant, or that the helper rebinds, costs one
  local, one statement and one line. The limit on cognitive complexity is over the whole chain: the
  entry function and every helper below it score at most 15 together. Like its reference it reports no chain that starts in a method
  or at module level.

### Cross-file index

A full run collects a `FileFacts` per file on the worker threads and merges them into one
`ProjectIndex`, which project rules read as `project.index`. A partial run builds neither.

```text
seedbed_project/src/
  facts.rs    what one file says: imports, bindings, definitions, variables, values, calls
  uses.rs     the names one file reads, as vulture counts them
  library.rs  the names that a library reads when a file imports it, from vulture's whitelists
  unread.rs   the names one file binds and does not read
  spaces.rs   the names each module binds and passes on to the modules that star-import it
  names.rs    what a dotted name denotes, through re-exports and star imports
  graph.rs    ImportGraph
  index.rs    ProjectIndex, the merge and the queries
```

- `files()` and `file(id)`: path, role, module, the project modules it star-imports and its `__all__`
  (`complete` is false when part of it cannot be read). `project.files[id.at()]` is the parsed file.
- `graph()`: an `ImportEdge` per import of a project module, with the importing statement, the file
  and `at_module_level` (false inside a function, true in a class body). `from a import b` is an edge
  to `a.b` when that is a module, otherwise to `a`. `imports` and `importers` list edges, `closure`
  every module reached (itself only through a cycle), and `shortest_chain(from, to, allowed)` the
  shortest chain over the edges `allowed` accepts, reading each edge at most once.
- An import of anything else is an `ExternalImport` in the same graph, with its full dotted name
  (`sqlalchemy.orm.Session`), statement, file and level. A project folder without `__init__` is
  neither. `external_imports(module)` lists those of a module, `external_importers(name)` those of a
  package and of everything below it. `shortest_external_chain(from, to, allowed)` ends with one of
  the external imports in `to`: leave out of `to` the ones a contract ignores.
- `definitions()`, `definitions_of(name)`: every function and class, with its decorators,
  its bases and the number of statements in its body, strings on their own left out. A name can have
  several definitions: branches, redefinitions, a `.pyi` beside a `.py`. `definitions_of` gives each
  with its `DefinitionId` and its file. A `Decorator` has its
  `node`, the names it denotes (none for a parameter) and `written`, its dotted name in the source
  without the call: `app.get` for `@app.get("/")`, nothing for `@table["key"]`.
- `variables_of(name)`: every statement that binds a module-level name to a value and is neither an
  import nor a definition, such as a constant. An annotation alone and a class attribute do not count.
- `resolve(name)`: what a dotted name from the config denotes. `Resolved::Names` holds the qualified
  names, through re-exports, each a definition, a variable, a module or something from outside that the
  project re-exports. `Missing` is a name in a project module that denotes none of these, which a rule
  reports. `Outside` is a name that no project module holds, such as `time.sleep`: use it as written.
- `is_ambiguous(name)`: definitions or variables of that name stand in different modules that share a
  module name, such as `util` under two source roots. See below.
- `importers_of(name)`: the files that take that name with `from ... import`, a star import included.
- `is_value(name)`: the name is read somewhere other than as the callee of a call. A decorator without
  a call, an annotation and the object of an attribute are such reads. `value_sites(name)` lists them,
  file by file in source order. For a name in a quoted annotation the node is the string.
- `calls(name)`: the call sites, with the function each runs in (a default or a decorator belongs to
  the scope around the function) and whether it is inside a `case` body. `calls_below("requests")`
  gives every callee below that prefix with its call sites, and reads no other callee. A call whose
  callee denotes two such names is under both.
- `kinds(class)`, `is_kind_of(class, kind)`: everything a class inherits from, through project
  classes, all definitions of that name together. `kinds_of(id)` starts from one definition. A base that does not resolve has a `Base` with no names.
- `is_name_read(name)`: a bare identifier or attribute name is read anywhere, by vulture's rules:
  `getattr` and `hasattr` with a literal, formatting with `locals()`, `__all__`, the original name of
  a renamed import and the keywords of a class pattern count, a keyword argument does not. A name in a
  quoted type counts, and an import of a library counts as reading what `library.rs` lists for it.
- `unread()`: every name that is bound and that `is_name_read` does not know, with its kind, file and
  node, file by file in source order. Vulture's own silences apply: an underscore on a variable, `self`,
  the imports of an `__init__.py`, and in a test file what a test runner calls.
- `descendants(names)`: every class that inherits from one of these names, however far, in one pass over
  the definitions. Use it instead of `kinds_of` when a rule asks about many classes.

Names are qualified: `module.f`, `module.Class.method`, `module.f.<locals>.g`, `builtins.len`,
`subprocess.run`. A `def` or `class` whose name is declared `global` is `module.f`. Each is the name where the thing is defined: `pkg.f`, re-exported from `pkg.a`, is
`pkg.a.f`. A name bound by several imports denotes all of them. `is_value`, `calls` and decorators
also know `.attr`, for an attribute whose object is unknown, may be something else, or is a project
name without a definition of that attribute, such as an inherited method. A name that may come from a
star import of an outside module, directly or through project modules, may be something else. So a method is unused by
name only when neither `module.Class.method` nor `.method` is found. A file with no module name is
known by its path. A star import also binds the submodules that the package names in `__all__`, unless
the package binds that name itself. Only the first 64 attributes of a chain are qualified, and a name denotes at most
1024 others.

Two source roots can each hold a module of the same name, such as `p/x/src/util.py` and
`p/y/src/util.py`. The index cannot tell which one an import means, so it merges their calls, values and
importers under one name. A rule that counts the uses of a definition, or says that it has none, must
leave a name alone when `is_ambiguous(name)`. A rule about one definition uses its `DefinitionId`.

`Names` settles each name of a module once. Names that re-export one another in a cycle are settled
together, so the order of the files does not matter. An import that leads nowhere denotes the name
as written. Which names a star import passes on is worked out only for modules that are
star-imported, and `importers_of` follows star imports when it is asked. Modules that star-import one
another in a cycle, and whose `__all__` does not limit what they pass on, form one `Circle`: they share
one set of public names, and a name that such a module does not bind denotes what every module of the
circle that binds it means. So the merge costs about as
much as the imports, plus the names each star-imported module really exposes. Keep it so: a chain of
800 star imports and 200 modules that all star-import one another are tests.

### Config

`[tool.seedbed]` in the project's `pyproject.toml` (plan, Config). An entry of `source`, `tests`,
`scripts` or `owners` without `*` or `?` is a path. One with them is a pattern anchored at the
project root: `*` and `?` match within one segment, and `**` as a whole segment matches zero or
more segments. `**` beside other characters in a segment, `[`, a backslash, `..` or an absolute
path make a pattern invalid. An entry covers a file when it matches the file's path or one of its
parent folders, so `apps/*/tests` covers everything under each such folder.

- The role of a file comes from the entry that matches the deepest prefix of its path. At equal
  depth a plain path beats a pattern, then test beats script beats production. A file under a
  `migrations` folder is a migration. A trailing `**` adds no depth: `apps/**` matches as deep as
  `apps`, and is still a pattern at a tie.
- Discovery walks only the folders that can lead to a covered file. A hidden file or folder is
  entered only when a segment without wildcards names it. A pattern that covers no Python file in a
  full run is an error (exit 2), as a missing root is; a partial run does not check it, and a run
  over named paths that together name every root is a full run and does.
- Each folder a source pattern matches is an import root (`packages/*/src`). A trailing `**` adds
  nothing to a root's name. A file inside a source root keeps the name that root gives it, whatever
  test or script entry also covers it.
- `settings` is the dotted name of the accessor of the project's settings, such as
  `django.conf.settings` or `backend.kernel.settings.settings`. It is optional, and without it
  `import-time-config` finds nothing. An attribute read or a `getattr` of the accessor and a call of
  it are each told by the use. A relative import of it is resolved against the file's module name.
- Rules test the `owners` lists with `PathPattern::covers`: an entry without a wildcard covers that
  file or everything under that folder.
- `guides` lists Markdown files, as paths without `*` or `?`, that `doc-paths` reads besides every
  `AGENTS.md` and `CLAUDE.md`. A listed file that does not exist is a finding on `pyproject.toml`.
- `records` lists parameter and variable names that hold a record, for `record-shapes`. A name whose
  singular is also listed (`jobs` beside `job`) holds many: a collection or a mapping of untyped
  values counts, a lookup in it does not.
- `config_class` is the dotted name of the settings class and `stripped_env` the dotted name of the
  constant of environment variables that subprocesses do not inherit, for `secret-registration`, which
  needs both. A name that denotes no class, or no variable, is a finding at `pyproject.toml`.
- A record name must be a Python name and a dotted name one of names joined by dots. Without its key
  a rule finds nothing.
- `exclude` is not this syntax: it is a list of gitignore patterns. A pattern with no `/` before its
  end matches at any depth (`tests`, `test_*.py`), one with a `/` is anchored at the project root
  (`apps/*/tests`), `**/` matches at any depth and a trailing `/**` everything inside a folder.
- `[[tool.seedbed.owned]]` rows drive `owned-literals`: `kind` (`dict-key`, `string-prefix` or
  `identifier`), `value`, `owners` and an optional `within`, both lists of entries as above. The rule
  reports a match in a file that `within` covers, any file without it, and no owner covers.
- `[[tool.seedbed.guarded]]` rows drive `guarded-awaits`: `first` and `second`, lists of qualified
  callees, and `decorator`, one qualified name. A name a project module holds and does not bind is
  a finding on `pyproject.toml`.
- An unknown `kind`, an empty list or string, and an `owners` or `within` entry that covers no file
  in a full run are errors (exit 2).
- `[[tool.seedbed.imports.contracts]]` takes import-linter's `name`, `type` (`layers`,
  `independence`, `forbidden`), `ignore_imports` and the keys of its type. A module expression is a
  dotted name where `*` stands for one segment and `**` for one or more, a layer is names joined by
  `|` (independent siblings) or `:`, each optionally in parentheses, and an ignored import is
  `importer -> imported`. A value that does not read this way, or a layer that repeats a module, is
  a config error.

### Structure rules

The rules under `crates/seedbed_rules/src/structure/` have their fixtures under
`resources/structure/`. No script reads the same definition as `vocabulary`, `owned-literals` and
`guarded-awaits`.

- `vocabulary` takes the string values of every class with a `StrEnum` or `TextChoices` base
  anywhere in the project, `auto()` included. A file that declares a word may spell it. Elsewhere it
  reports a list, set, tuple or dict keys holding two or more words, and one word in a comparison, a
  `match` value or a keyword `field` or `field__lookup` of a field declared with `choices=X.choices`.
  Quoted annotations are not read. Words that several classes share name the first of them.
- `owned-literals` reads one file at a time, so a partial run has it too. A `string-prefix` is a
  string that starts with `value`, or the first piece of an f-string that does. An `identifier` is
  any name token or name in a quoted annotation, one finding per line. Its findings carry no
  subject: an allow entry names the file.
- `sync-in-async` (`src/house/`) reports only `TestClient` in tests. Everywhere else it reports blocking
  calls in async code, the thread bridges and every `asyncio.to_thread` without an allow entry.
- `guarded-awaits` looks at what each function awaits itself, not at its nested functions, and
  exempts tests and migrations.
- `classes` gives every class definition one kind from its bases and `@dataclass`. The listed bases
  are in `crates/seedbed_rules/src/structure/bases.rs`, by qualified name, and there is no setting for
  more. `unused` reads its framework bases from the same file. A listed name wins over a project
  definition of it, such as a stub under `typings`. `Generic` and the
  JSON classes are listed also under `_typing`, `json.encoder` and `json.decoder`, which define them. A base
  that has no kind leaves the class without one, whatever its other bases are. When a base name has
  several definitions in the project, they must agree. A class with the name of its base inherits from
  the definitions above it. A base that a name binds in several ways, as in `try: import simplejson
  as json` with `except ImportError: import json`, takes the alternatives that are listed or defined
  in the project and ignores the others. A variable of that name does not count, so an assigned
  alias (`Alias = models.Model`, `IntBox = Box[int]`) has no kind.
- A class `Meta` directly in a class that has no kind is not reported for having none: the finding is
  the owner's. A `Meta` with a kind of its own is checked as that kind.
- In a record, protocol, choices or `Meta` class, an assignment of a lambda, `property`,
  `classmethod` or `staticmethod` call is behavior, and so are an augmented assignment, a `type`
  statement and an `if` block. A protocol stub is a docstring, `...`, `pass` or
  `raise NotImplementedError`, called or not.

`route-modules` reads the files directly in a `features/<name>/` folder. A row of `ROUTES` is a call of
`starlette.routing.Route` or of a project class named `Route`, such as kos's record. A project function
named `error_response` is an error response, and so are FastAPI's and Starlette's `HTTPException` and
their response classes with a status of 400 or more. A conditional status is an error when one of its
branches is. A literal message is found through lists, tuples, sets, comprehensions, `.join`,
`.format`, `dict(...)` and dicts. In a dict only the values under `description`, `detail`, `details`,
`error`, `errors`, `message`, `messages`, `msg`, `reason`, `text` and `title` are messages, at any
depth, so `{"code": "not_found"}` is legal. A keyword of a raise or of `error_response` that is not
one of these names may hold a collection of literals. `messages.py` holds imports, upper-case names
bound to values, with no lambda in a value, and functions that build a message. An `async def` or a
class there is a finding.
In `schemas.py` a lambda bound by an assignment at module level or in a class body, alone or in a
collection, is a function. A lambda passed to a call, such as `Field(default_factory=lambda: [])`, is
legal.

### Documentation rules

`doc-paths`, `scripts-index` and `decision-records` live in `crates/seedbed_rules/src/docs/`, with
folder fixtures under `resources/docs/`. They read Markdown through `docs/markdown.rs`, which knows
lines, fences, `## ` headings, backtick spans and link targets, and nothing else. They find files with
`seedbed_project::listed_files`, which walks the project, or one folder of it, honouring `.gitignore`
and `exclude` and skipping hidden names. A folder it cannot read is a finding on that folder, and
the rest is still listed.

- `doc-paths` checks spans inside fenced blocks too. A span is a path when it holds a `/`, only
  letters, digits and `_.-/`, and starts with a folder at the project root. A symbol after `::` is
  looked up in the Python file: a definition, or a name bound outside every function.
- `scripts-index` reads only the direct `.py` and `.sh` files of `scripts/`, and flags imports of
  `scripts` or of one of those files by name, outside `scripts/`. A name that the standard library or
  a module of the project outside `scripts/` also has is left alone. A third-party package of the
  same name (`scripts/requests.py`) cannot be told apart and is reported.
- A backtick span may cross a line end but not a blank line, a fence, a heading, a table row or the
  start of a list item. A run of N backticks closes at the next run of N, else it is text, and an
  escaped backtick opens nothing. A heading of `docs/architecture.md` is judged by the paths in its
  code spans and by the names in the rest of its text.
- `decision-records` numbers records from 0001. A link to a decision that does not exist is a finding
  in a plan of any date. Links and mentions inside a fenced block are examples, not links. Plans must link a
  decision from the first one, which is the earliest plan that links an existing record.

### Import contracts

`import-contracts` (`crates/seedbed_rules/src/structure/`) checks the contracts over the import
graph of the whole project, function-level and `TYPE_CHECKING` imports included, with the chain
search of import-linter: every direct import, then shortest chains through modules outside both
ends (and outside the other modules of an `independence` contract or the other layers of the
container), each chain's first and last imports spent once found. A finding sits at the first import
of a chain. A forbidden module whose first name is no project package is external.
`make rules-contracts` compares both tools on the fixtures, on the contracts of the three projects,
and on the contracts of `tools/rules/trials/<project>.toml`, which the projects break. Kept or broken
must agree, and so must every edge of a `layers` or `independence` contract. For `forbidden` the
direct imports must agree, each longer chain of seedbed must end in an import that ends one of
import-linter's, and each of import-linter's must share its first or last import with one of
seedbed's. The tools differ where:

- Every module that starts a chain through a shared middle is reported, also for `forbidden`, where
  import-linter names one of them. There it also spends the middle imports of a chain, so between
  chains of equal length the two may name different middles.
- A first import spent by one chain, or a last one, hides a longer chain that needs it. That chain
  shows up once the reported import is gone.
- A wildcard that matches no module and a contract that matches none (an empty list, or only optional
  layers that are all missing) are findings at `pyproject.toml`, where import-linter keeps the
  contract. A module that matches nothing and an ignored import that matches nothing are findings
  too, and errors in import-linter.
- A submodule of an external package (`google.cloud`) is accepted in `forbidden_modules`.
  import-linter refuses it and takes top-level names only.
- A folder without `__init__.py` still names a package.
- A `from pkg import *` adds an edge to `pkg` only, as in import-linter, also when `__all__` lists
  submodules.

`shared-fan-in` reads `owners.shared`. The owner of a file outside those folders is its first folder
below the `source` entry that covers it, one deeper for a folder below `apps` or `features`. The
owner of a file outside `source` is the top folder of its path, such as `scripts`, `docs` or `tests`.
A reader inside a shared folder counts as one owner, `shared`. A file with the test role is not a
reader, wherever it is, so a module that only tests import has no owner. kos's `check_kernel_fan_in.py` also makes each `pipeline/steps/<x>` an owner,
while the rule counts all of `pipeline` as one.

`banned-imports` takes the target from `project.requires-python`. Without a lowest version there it
reports that on `pyproject.toml` and checks nothing else. No version is assumed.

### Unused names

`unused` reports what `project.index.unread()` lists, except the names that something outside the
project reads (`structure/unused/exemptions.rs`). The subject of a finding is its dotted name with the
name itself, such as `Ledger.total` or `LIMIT`, so that an allow entry covers one name. Tests are exempt:
a test file counts only for the names it reads. Outside tests these are exempt:

- A dunder of any kind. `__all__` and quoted types are reads, not exemptions.
- An annotated field of a dataclass, a `NamedTuple`, a `TypedDict` or a class with `Protocol` among its
  own bases. Every class attribute of a Pydantic, SQLModel, SQLAlchemy, Django or Django REST framework
  class, of a framework class in `structure/bases.rs` and of a class under a decorator of `attrs`, where
  `x = attr.ib()` is a field too. A member of an `Enum` is a name like any other.
- A class `Meta` in the body of any class, with everything in it, and `model_config` in any class body.
- A parameter of a stub in a protocol, under `@overload` or in a `.pyi`. A stub is the same thing for
  every structure rule (`is_stub` in `structure/function.rs`): a docstring, `...`, `pass` or
  `raise NotImplementedError`.
- A definition or a module-level variable named by a dotted string in a Django settings module: one that
  binds `INSTALLED_APPS`, or that a star import joins to one.
- `revision`, `upgrade` and the other Alembic names at the top of a module that binds `revision` and
  `down_revision`; the hooks of a SQLAlchemy `TypeDecorator`; the thread counts of an onnxruntime session.
- A function under a decorator that registers it: the skill's 19 patterns, and `fixture` without a dot.
  Pydantic's validators and serializers are matched by their whole last name, so `cache_invalidator`
  and `app_validator` register nothing.

### Fixtures

`crates/seedbed_rules/resources/<group>/<rule>/` holds `bad__<n>.py`, each with a `bad__<n>.txt` of
`line:column: message` lines, and `ok__<n>.py`, which must give no finding of the rule. The group of
a house rule is `house`. Every house rule needs both kinds: one bad file for each branch of its
definition, one ok file for each exemption. Ruff codes are compared with ruff instead (see Ruff codes).
`tests/fixtures.rs` runs each fixture in every role
and expects nothing in an exempt one.

A rule that needs config or several files uses the folder form, and a rule may mix both.
`bad__<n>/` is a project (a `pyproject.toml` and source files) with `bad__<n>.txt` beside it holding
`path:line:column: message` lines, the path relative to the folder; allow table faults and
`push_path` findings are listed there too, at line 0 when they have no line. `ok__<n>/` must give no
finding of the rule. A number is used by a file fixture or a folder, not both. Each folder is copied
outside the repository, so that no ignore file above it applies, and runs once as a full run through
`Config::load` and `discover`, with the roles its config gives.

### Inventory

`crates/seedbed_rules/inventory.tsv` has a row (name, origin, group, batch) for every rule the plan
asks for. `tools/rules/check_rules.py` compares it with what `seedbed list` prints. A rule with a row is
registered and has fixtures, or its name is in `pending.txt`; a registered rule has a row with the
same origin and is not in `pending.txt`. Names only leave `pending.txt`: the batch that registers a
rule removes it. The script compares both files with their versions at `HEAD`: a name of the
committed inventory must stay in `inventory.tsv`, and only a rule with a new inventory row may be
added to `pending.txt`.

### Ruff codes

A rule with the origin `ruff <CODE>` has ruff's own name and lives in
`crates/seedbed_rules/src/ruff/<group>/`, listed in the `RULES` of `ruff/<group>.rs`. It reports what
the pinned ruff reports: same path, line and column. The message is ours.

- `tools/rules/ruff_inventory.py` writes the rows of `inventory.tsv` from the union of the three
  projects' selections. `tools/rules/ruff_groups.py` gives each code its group and batch, and
  `tools/rules/ruff_dropped.tsv` the codes left out, each with its reason.
- `resources/ruff/` holds ruff's own fixtures, unmodified, with its licence. `fixtures.tsv` there
  names the files of each code. `resources/ruff_added/<group>/` holds ours, for a code whose fixtures
  seedbed cannot read or that show too little. A file there is named after a code of the inventory,
  or the run fails.
- `tools/rules/diff_ruff.py` runs ruff with `tools/rules/ruff.toml` (line length 120 and the limits of
  D2, nothing else) and `--ignore-noqa`, and compares each registered code on every fixture file in five
  runs: Python 3.14, 3.13, 3.12, 3.10, and `fixtures-stubs`, where each `.py` file is staged as a `.pyi`.
  With `--corpus`, a part of `make rules-corpus`, it also compares them on the three projects and the
  standard library. A code for which ruff finds nothing in its own fixtures fails the run. A predicate
  that explains no difference fails only with `--corpus`, so `make rules` passes with one.
- A fixture that seedbed or ruff refuses is listed in `tools/rules/ruff_refused.tsv`, as
  `<run>:<path>` when it is refused in one run only.
- A predicate that depends on scope reads the syntax tree through `tools/rules/ruff_scopes.py`, never the
  text of the file. `Difference.both` holds the places both tools report: a predicate for a double
  report requires its place to be there.
- `tools/rules/ruff_exempt.tsv` holds the roles of D9. A rule whose `exempt_roles` differ fails.
- A difference that is meant has a predicate in `tools/rules/ruff_expected/<group>.py` and an entry
  in `crates/seedbed_rules/differences/<group>.md`, under the same contract as `differences.md`.
- `ruff/trees.rs` gives a rule the file and its quoted annotations as separate trees, for the codes
  that ruff also reports inside a quoted annotation.
- `Semantic::linear` replays the order in which ruff visits a file: which binding a read sees, what a
  binding shadows and whether it is used. `Semantic::in_type_definition` says whether an expression or
  a string is a type to ruff. Rules ask these two instead of deciding it themselves.
- `ruff/shared.rs`: rules that walk the same nodes compute their matches once per file and filter by
  code.
- `ruff/seen_name.rs` answers what a name or a callee refers to where ruff looks it up, and
  `resolved_names` whether it is a given builtin. No rule asks the semantic model itself. The caller
  says when the lookup happens (`When`), because a later binding or a `del` changes the answer.
  The path of a name is `.int` for the true builtin and `builtins.int` for an imported one: list both
  only where ruff's table does.
- Before a new helper, look in `ruff.rs`: `reached_binding` and `typed_bindings` (the binding and the
  value behind a name), `class_bases`, `method_kind`, `decorators`, `python_type`, `comparable` (same
  code), `call_arguments`, `side_effects`, `truthiness`, `immutability`.
- `target_version::targets` is false for a project without `requires-python`, where ruff assumes 3.11:
  seedbed has no default version, so a rule that asks for a version stays silent there. Only
  `Semantic::new`, whose `Dialect` holds the lowest version, reads such a project as 3.11.
- `tools/gen_nfkc.py` writes `seedbed_python_ast/src/nfkc/table.rs`; run it by hand with
  `python3.14`. `Ast::identifier` returns a name after NFKC, as Python reads it. Compare names through
  it, never through the text of the node.

### References

`tools/rules/corpus.tsv` pins the commits of sisif, kos, helmut and the seedbed skill.
`tools/rules/corpus.py` exports them with `git archive` into `target/rules-corpus/` and never writes
in the repositories. It exports again when the commit, the config, `corpus.py` or any exported file
changes: the stamp beside each tree holds a digest of them. Files that are not Python and hold a NUL
byte are exported empty. The projects have no `[tool.seedbed]` table of their own, so
`tools/rules/projects/<project>.toml` is appended to the exported `pyproject.toml`.

`tools/rules/references.tsv` names the script each house rule replaces and the exported tree it is
read from. `tools/rules/diff_house.py` gives that script every file seedbed checked, drops the
findings of both sides in the rule's exempt roles, and compares path, line and message. It prints a
line for every difference and fails on one that nobody explained. When seedbed refuses a file
of a tree, it surveys that tree a second time with the refused files in `exclude`, because project
rules do not run while a file is refused. A rule with no script has a row
with `none` as its tree and the reason in the `module` column: the run lists it as not compared. A
new house rule needs one of the two rows, and a registered rule without a row fails the run after
the others are compared. A rule in `TEMPLATE_RULES` of `diff_house.py` gives its script every
tracked `*.html` file under a `templates` folder instead of the Python files.

The run also fails when a tree has no file compared, or when a `.py` or `.pyi` file is left out of
discovery, refused by seedbed or unreadable by the reference without a row in
`tools/rules/expected_files.tsv` (tree, kind, path, error), and when a listed file is present and no
longer behaves that way. The wanted files are the tracked ones of a pinned tree and, for the standard
library, every file of the folder outside `site-packages`, hidden folders included. The default
folder is that of the `python3.14` on `PATH`, which may hold no `test/` folder (655 files for the
pinned 3.14.10); the run prints the folder and version it read. The full comparison needs
`SEEDBED_STDLIB` naming a full library (1871 files for 3.14.7).

Project rules are skipped when a file is refused, so `diff_house.py` surveys such a tree again
without the refused files. `indirection`, `one-liners` and `short-functions` name modules
from the import root of the tree, not from the reference's own checkout (`ROOTED` in
`tools/rules/reference.py`).

Neither rule reports a definition whose name is bound in another way in the same scope when the
definition or the other binding is under a block or set through `global` or `nonlocal`, such as the
fallback of an optional import: its uses cannot be replaced by the body. `short-functions` also
leaves alone a function whose only call is inside itself.

A difference is a bug to fix, or it is meant. A meant one has a predicate in
`tools/rules/expected.py` and an entry of the same name in `crates/seedbed_rules/differences.md`,
which describes the format. A predicate that explains nothing in any tree fails the run, also with
`ONLY` for that rule, so one that matches only in the full standard library needs `SEEDBED_STDLIB`.
So do predicates of a rule that is not registered. Never narrow the corpus or a fixture to hide a
difference.

`unused` is compared with vulture, which `make rules-tools` installs: its row names the tree `venv`, and
`tools/rules/reference_vulture.py` runs it at confidence 60 with no ignore options. The exemptions of a
rule in `unexempted()` (`registry.rs`) are not part of the comparison: `corpus --unexempted`, an example
of `seedbed_cli`, prints what such a rule finds without them, over the files that parse. Its fixtures
test the exemptions.

`tools/rules/diff_graph.py` (`make rules-graph`) compares the import edges between the modules of
`src/backend` in kos and helmut with those of grimp, the graph behind import-linter. Any difference
fails. grimp does not look into a folder without `__init__.py` inside a package, so the run lists the
modules there and leaves them out.

### Templates

`seedbed_project::templates` lists the templates: the `*.html` files under a folder named
`templates`, at the project's root or under an entry of `source`, `tests` or `scripts`, without what
`.gitignore` and `exclude` leave out and without hidden folders that no entry names.
`docs/markup.rs` reads their tags and attributes and is not a full HTML parser. It skips HTML and
Django comments, reads no tags inside `script`, `style`, `textarea` or `title`, and treats `{% %}`
and `{{ }}` as opaque, so their quotes do not split a tag.

`template-markup` reports a `<script>` that has a body or no end tag, unless its `type` is
`application/ld+json`, and every `style=` and `on<letters>=` attribute. Mail templates under an
`email` folder are not judged. An allow entry that names the template's path is for an embed: it
excuses the inline script only. A `style=` or `on<letters>=` finding has the attribute's name as its
subject, so only `"<path>::<attribute>"` excuses it.

`tools/rules/diff_contracts.py` (`make rules-contracts`, part of a full `rules-corpus`) runs
`lint-imports`'s checks on the contracts in `tools/rules/projects/` and in the `import-contracts`
fixtures.

### A project's own rules

A rule that only one project needs lives in that project's repository, in a crate copied from
`crates/seedbed_rules/resources/project-template/` (to `tools/seedbed/`, for example). Rename the
package, set `rev` of both dependencies to the seedbed commit to use, always the same one, and commit
the crate's `Cargo.lock`. A rule is one file with one `Rule` constant, written as in Rule template,
and `main.rs` passes it to `seedbed_cli::run`.

- The project runs that binary instead of `seedbed`, in its `Makefile`, hooks and CI:
  `cargo run --release --quiet --manifest-path tools/seedbed/Cargo.toml -- check`. It has every
  built-in rule and the project's own, and the same commands, allow tables, baseline and `--timings`.
  The plain `seedbed` does not know the project's rules and refuses their allow tables.
- A name that a built-in rule has is an error (exit 2): "two rules are registered as ...".
- `seedbed_rules` is the only crate a rule names. `Rule`, `Check`, `Origin`, the contexts and the
  diagnostics are at its root. `seedbed_rules::syntax` has the tree, `Ast`, `NodeType`, `Constant` and
  positions, `seedbed_rules::semantic` has `Semantic`, its `Place` and what it returns, and
  `seedbed_rules::project` has `ProjectIndex`, the import graph, `Config`, `Role` and modules. Add a
  type there when a project's rule needs it.
- Shared helpers in `syntax`: `call(ast, node)` gives a call's arguments by name or position,
  `written(ast, node)` its text on one line with normalised quotes and spaces, and `last_name`,
  `child_in` and `parameters` read a node. `FileContext::names_of(place)` gives the names an
  expression denotes, relative imports made absolute, `ProjectContext::definitions_at(file, place)`
  the functions and classes behind it in any file, each once, through re-exports and star imports,
  and `ProjectContext::file(id)` the file of a definition or call site. `names_of` reads one file, so
  it gives no name for what a star import may bind: ask `definitions_at`, which goes through the index.
- Everything else stays private: the helpers of `ruff/`, which answer as ruff does, the runner, and the
  config tables that drive one built-in rule.
- The template's rule tests itself on small source trees: `seedbed_cli::execute` takes a `Session` with
  a temporary folder and the rules, and writes into buffers. Keep the rows of the own rule, because
  the built-in rules run too.

`crates/seedbed_cli/tests/template.rs` copies the template under `target/`, points it at the workspace
by path, runs its tests and its binary offline. After a change to the public API that the template
uses, set its `rev` to a pushed commit that has the change.

### Command line

`seedbed check [path...]`, `survey`, `baseline`, `list` and `explain <rule>`; `seedbed --help` lists the
flags. The exit code is 0 without new findings, 1 with findings and 2 when seedbed could not run (a bad
flag, a broken config, an unreadable file, or a full run that finds no Python file; the message says
when ignore files hide them). Named paths that are all skipped exit 0. Text from the project in text
rows and on the error stream has its control characters, line and paragraph separators and
bidirectional controls escaped.

seedbed reads regular files only. A `pyproject.toml`, `.gitignore`, source file given to the runner
or baseline that is a symbolic link or not a regular file is never opened: it is an error with exit
code 2. The walk does not follow links, so a linked source file is left out.

The walk honours the `.gitignore` files of the folders it visits and, when the project is inside a git
repository, those from the folder that holds `.git` (a file, or a folder with `HEAD`) down to the
project. In them and in `exclude`, braces are literal, as in git. Their patterns apply to
what is inside the project, so a project that is itself in an ignored folder is still read. Nothing
above the repository, no global ignore file and no `.git/info/exclude` is read.

`seedbed check --timings` prints integer microseconds on the error stream. `discover` (the config and
the walk) and `total` are wall time. `read`, `parse` (tokenize, parse, check and the `Ast` index),
`analyse` (the semantic model, with annotations deferred when the lowest `requires-python` version is
3.14 or later), `index` (the facts of each file and their merge, 0 in a partial run) and `rules` are
summed over the workers, so together they exceed `total`. Project rules run on the same number of
workers after the last file, and `rules` adds the elapsed time of each, not of threads a rule starts.

## Rules for every crate

Enforced by `Cargo.toml` `[workspace.lints]`, `clippy.toml` and `tools/check_core.py`.

- Take lints from the workspace: `[lints] workspace = true`.
- No `unsafe`. It is forbidden, not warned.
- No `unwrap`, `expect`, `panic!`, `unreachable!`, `todo!` or `unimplemented!` outside tests. Encode
  the constraint in a type or return an error value.
- No wildcard `_` arm when matching an enum. List the variants, so adding one is a compile error.
- No `as` casts. Use `From`, `TryFrom` or an explicit helper.
- No `impl Trait` in parameters, no float arithmetic.
- Suppress a lint only with `#[expect(lint, reason = "...")]`, never `#[allow]`. If the lint is about
  dead code, delete the code. `make grammar` fails on an `expect(...)` naming `dead_code` or any
  `unused*` lint anywhere under `crates/`, inner `#![expect(...)]` and `cfg_attr(..., expect(...))`
  included. The entry point `parse_rule` reaches every `parse_<rule>`, so a rule function is never dead code.
- No comments of any kind: no `//`, no `/* */`, no `///` or `//!` doc comments. Names, types and
  small functions carry the meaning. This applies to config files, scripts and the Makefile too.
- Narrow visibility by default: `pub(crate)` or `pub(super)` unless another crate needs the item.
- One `impl` block per type, next to the type.
- Modules use `lexer.rs` plus `lexer/cursor.rs`, never `lexer/mod.rs`.
- Tests live in a `#[cfg(test)] mod tests` at the bottom of the file or under `tests/`. Do not prefix
  test names with `test_`.
- No `print!`, `eprintln!` or `dbg!` in library code.
- Functions stay under 100 lines, 5 arguments and 4 levels of nesting.
- `make clippy` checks all targets for unnecessary collections, unused results and
  avoidable allocations. Clippy flags estimated stack frames above 16 KiB and
  large by-value arguments above 128 bytes where its lint applies. Keep the
  nesting limit tests too. A single frame estimate cannot bound a recursive parse.
- A second Clippy pass on libraries applies the cognitive complexity threshold
  of 20. It also checks for discarded errors and must-use values, eager fallback
  calls, string addition and direct string slicing. Examples can translate errors
  into their own protocols. Test functions can group related assertions.

### Rust design review

Use the [Rust API Guidelines](https://rust-lang.github.io/api-guidelines/checklist.html)
and [Rust Design Patterns](https://rust-unofficial.github.io/patterns/) for new APIs.
Prefer opaque identifiers when mixing indices would be a bug. Borrow input slices
and use ranges for source text. Check who owns a value before cloning or boxing it.
See Microsoft's [patterns book](https://microsoft.github.io/RustTraining/rust-patterns-book/)
and [engineering guidelines](https://microsoft.github.io/rust-guidelines/).

Keep the verified subset below. An idiom that requires closures can usually be
expressed with a plain branch. For changes to scanning, parsing, allocation or tree
layout, compare both release builds including destruction. Use the
[Rust Performance Book](https://nnethercote.github.io/perf-book/) to choose measurements.
A consistent slowdown calls for investigation even if the automated limits pass.

Not enforced, still expected:

- Imports go at the top of the file.
- Prefer `match` and early returns over nested `if let`.
- Look for an existing helper before writing a new one. Check neighbouring files for the pattern.

## Extra rules for verified crates

Enforced by `tools/check_core.py` on non-test code.

- `#![no_std]`, no dependencies, no build script. Only `core` and `alloc`. Charon accepts
  `#![no_std]` with `extern crate alloc`.
- Call only standard library functions the Aeneas Lean library models. Any other call is emitted
  as an `axiom` in a `FunsExternal_Template.lean`, which `make verify` rejects. Observed:
  `u8::is_ascii_digit` and `Vec::pop` have no model; `?` on an `Option` has no model (its
  `Try::branch` and `FromResidual` become axioms), so `match` on it even where clippy suggests
  `?`, while `?` on a `Result` translates; `matches!` with range patterns, slice `len`
  and indexing, `Vec::new`, `push`, `len` and indexing, `&'static str` returns, byte string
  literals passed as `&[u8]` (an `Array.to_slice` of the bytes), `Option` of a tuple, a loop
  returning a tuple, and `&` and `|` on `u8` (`&&&` and `|||` in Lean) translate.
- No closures, no `Fn`/`FnMut`/`FnOnce`, no `dyn`. Dispatch with an enum and `match`.
- No loop inside a loop in one function. Move the inner loop into its own function. This is a
  project choice: Aeneas translates a loop inside a loop into two recursive functions as long as
  nothing jumps to the outer loop, but one loop per function keeps one invariant per proof.
- No loop labels. Observed: `break 'outer` fails with "Breaks to outer loops are not supported
  yet", Aeneas exits 1 and the function becomes an `axiom`.
- No `assert!` or `debug_assert!` family. This is a project choice: Aeneas translates `assert!` to
  `massert`, a proof obligation, but a failure should be an error value and an invariant a Lean
  lemma.
- No `macro_rules!`, no `async`.
- No `#[cfg(...)]` other than `#[cfg(test)]`.
- No imports inside functions.
- No `Cell`, `RefCell`, `Rc`, `Arc` or atomics (clippy `disallowed-types`).

## Parser template

Every rule is one function, in the file under `parser/` that the module table names (or
`statement.rs` and `expression.rs`, where the first rules were written), with this signature:

```rust
pub(super) fn parse_<rule>(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId>
```

`Step<T>` is `Result<Option<Hit<T>>, ParseError>`, defined in `parser.rs` with the state:

```rust
struct Parser {
    tokens: Vec<Token>,
    arena: Tree,
    memo: MemoTable,
}

struct Hit<T> {
    value: T,
    end: usize,
}

type Step<T> = Result<Option<Hit<T>>, ParseError>;
```

- `Ok(Some(Hit { value, end }))`: matched; `end` is the index of the first significant token the
  rule did not consume.
- `Ok(None)`: no match; the caller's position is unchanged, because a position is a value.
- `Err(_)`: hard failure, passed up with `?`: `InvalidSyntax { offset }`, `TooDeep { offset }` from the depth
  budget, or `TooLarge` when the arena outgrows `u32`.

`T` is `NodeId`, or `Vec<NodeId>` for `statements`, `statement` and `simple_stmts`, whose CPython
actions return a list; their correctness statement is `ListSpec` (see Proof template). `state.tokens` holds the significant tokens only (no `Comment`, no
`NonLogicalNewline`), `state.arena` is the `Tree` being built, and `state.memo.rows` has one
eight-byte `MemoRow` per significant token. The first word holds `Primary`.
Zero means `Unknown`, one means `NoMatch` and a match stores
`2 + 1024 * node + (end - pos)`. The second word uses the same codes in its
low 30 bits. The high two bits select `Expression` alone (00), both
`Expression` and `BitwiseOr` (01) or `BitwiseOr` alone (10). A write to
`BitwiseOr` can use an empty word. A later write to `Expression` can share it
if the entire code agrees. Every other rule starts as `Unknown`.
When a write cannot use this representation, the parser copies all answers to
a 112-byte `ExtraRow` containing all 14 slots. The high bit of the primary word
marks the move. The second word now holds the zero-based index into `state.memo.extra`.
`empty_memo` reserves capacity for one extra row per eight positions. The vector can
grow, and reallocation preserves the indices.
Each eight-byte `MemoSlot` in the extra row holds a `NodeId` and a `u32` encoding of the end position.
Zero means `Unknown`, and `u32::MAX` means `NoMatch`. A match
stores its end plus one, including end zero. The existing `MAX_TOKENS` limit keeps that
encoding below `u32::MAX`. `memo_get` decodes the selected slot
into a `Memo`, and `memo_put` updates one slot in place.
The node arena reserves one slot per significant token plus one per eight tokens.
This extra capacity reduces reallocations on files with more nodes than tokens.

The per-rule entry point is the target for per-rule tests and keeps every `parse_<rule>` alive,
so no `expect(dead_code)` is needed:

```rust
pub fn parse_rule(
    source: &[u8],
    tokens: &[Token],
    rule: Rule,
) -> Result<Option<RuleMatch>, ParseError>
```

It starts the parser exactly as `parse` does (`start_parser`), runs the rule's `parse_<rule>` at the first
significant token and returns `None` when the rule does not match, or a `RuleMatch`: the `tree`
built, the `value` (`RuleValue::Node`, `Nodes` for the list rules, `Comparison` for
`compare_op_bitwise_or_pair`, `Arguments` for `arguments`, `Pair` for `double_starred_kvpair` and `kvpair`, `Pairs` for `double_starred_kvpairs`, `Parameter` (a `NameDefaultPair`) for `lambda_param_with_default` and `lambda_param_maybe_default`, `SlashDefaults` (a `SlashWithDefault`) for `lambda_slash_with_default`, `StarParameters` (a `StarEtc`) for `lambda_star_etc`, `Operator` for `augassign`) and `end`, the byte offset where the
match ended. `Rule` is generated into `parser/dispatch.rs` by `tools/gen_dispatch.py` (`make
generate`, checked by `make generated`) from the required rules of `python.gram` and the
`parse_<rule>` functions: one enum per parser file, split in two when it holds more than 24 rules
(`ExpressionRule1`, `ExpressionRule2`), each with one `match` and no arm over 100 lines, and a
`Rule` that nests them (`Rule::Expression2(ExpressionRule2::Sum)`). They are public under
`seedbed_python::dispatch`, with `parse_rule`, `RuleMatch` and `RuleValue` at the crate root. A new
rule needs nothing there: its function and the grammar are enough, and `make generate` adds the
variant. The Lean side is `parse_rule_total` in `lean/Proofs/Parser/Dispatch.lean`.

Helpers, in `parser.rs` unless named otherwise:

- `at(state, pos, kind)`: the token at `pos` has kind `kind` (`false` past the end). Hard keywords
  are kinds (`KwPass`, `KwIf`).
- `at_soft_keyword(source, state, pos, word)`: a `Name` token whose text is `word` (`b"type"`).
- `optional(state, pos, kind)`: `[tok]`, returns `pos + 1` or `pos`.
- `descend(state, pos, budget)`: `Err(TooDeep)` when `budget` is 0, otherwise `Ok(budget - 1)`.
- `no_match()` and `matched(value, end)`.
- `memoized(source, state, pos, budget, Memoized::X)`: returns the memo entry, or on `Unknown`
  runs `memo_dispatch`, which calls `x_raw`, and stores the result with `remember`.
- `left_recursive(source, state, pos, budget, Memoized::X)`: returns the memo entry, or on
  `Unknown` runs `grow`. Each round stores its seed (initially `NoMatch`) and tries to extend it.
  The last seed is the answer. When budget remains, `first_round` goes directly to the base
  alternative of `primary` and `t_primary`. Their other alternatives start by reading the failed
  seed. At zero budget the ordinary dispatch retains the depth error. A matched `primary` can
  only grow before `.`, `(` or `[`. Otherwise `stop_growth` lets the parser return the
  seed without building another copy of the atom. This can change arena lengths and node IDs.
  The tree reachable from the root stays the same. A `(` still tries a generator expression
  before an ordinary call.
- `repeat_separated(source, state, budget, Separated::X, first_item(value, end))`: the rest of a
  gather `sep.e+` after its first element. `Separated` names the separator and the element rule
  (`separator`, `separated_item`). Add a variant for a new gather. The alternatives in `bool_op`
  and `star_expressions_tuple` need at least two elements. Check for the separator before allocating
  the vector, then check that the next element actually matched. If there is no separator or
  the second operand fails to match, `bool_op` returns the first operand. Similarly, `power_operator`
  returns its left operand if there is no `**` or the right operand fails to match. Both propagate
  errors. This implements the grammar's fallback without a second call at the original position.
- In `parser/action.rs`: `finish(state, kind, start, end)` pushes a node whose range runs from the
  start of token `start` to the end of token `end - 1` and returns `matched(node, end)`. An empty
  match (`start == end`) ends at the end of the last non-layout token before `start`
  (`last_solid_end`: it skips `EndOfFile`, `Newline`, `Indent` and `Dedent`), as `Spec.extra`
  does; a non-empty match still ends at token `end - 1` even when that is layout (see Known gaps);
  `add_node`, `add_name`, `store_name` (a `Name` in `Store` context), `add_constant`,
  `add_number`, `add_list` and `add_cmp_operators` (push a sequence, return its list),
  `make_arguments(state, parts, start, end)` (`_PyPegen_make_arguments`: an `ArgumentParts` of the
  slash lists, the plain names, the names with defaults and an optional `StarEtc` becomes an `Arguments`
  node: positional-only are the slash names, then the names of a `SlashWithDefault`; `defaults` are
  the slash defaults then the others; `kw_defaults` has one entry per keyword-only name),
  `empty_arguments` (an empty `Arguments` at an empty range, as `finish` ranges an empty match),
  `name_default_pair`, `slash_with_default`, `star_etc` (`NameDefaultPair`, `SlashWithDefault` and
  `StarEtc`, the plain structs of `parser.rs` that `RuleValue` carries), `add_arg` (an `Arg` whose
  range and `arg` are the name token), `pair_names`, `pair_defaults`, `pair_optional_defaults`,
  `singleton_seq`, `seq_extend`. Port
  CPython's `_PyPegen_*` helpers here.

The shape of a rule:

- It calls `descend` first and passes the smaller budget to every call. A helper that is not a
  rule only descends when it is on a cycle the rules' own `descend` does not cover (`conditional`
  and `unary` do). Between two rule calls of the specification there are at most two `descend`
  calls (see the depth budget below).
- It tries the alternatives in grammar order. The first alternatives are helpers returning
  `Step<NodeId>`, each followed by `if let Some(hit) = found { return Ok(Some(hit)); }`; the last
  alternative is returned directly.
- An alternative tests tokens with `at` and returns `no_match()` on a mismatch, calls rules and
  returns `no_match()` on `None`, and ends with `finish`.
- A loop is in its own function, and it continues only while the end moves right
  (`hit.end > sequence.end`), so the token index bounds it.

Plain alternatives, one token (`pass_stmt: 'pass'`):

```rust
pub(super) fn parse_pass_stmt(
    _source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::KwPass) {
        return no_match();
    }
    finish(state, NodeKind::Stmt(Stmt::Pass), pos, pos + 1)
}
```

Plain alternatives, two of them (`raise_stmt: 'raise' expression ['from' expression] | 'raise'`):

```rust
pub(super) fn parse_raise_stmt(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = raise_with_exception(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    if !at(state, pos, TokenKind::KwRaise) {
        return no_match();
    }
    let kind = NodeKind::Stmt(Stmt::Raise {
        exc: None,
        cause: None,
    });
    finish(state, kind, pos, pos + 1)
}

fn raise_with_exception(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwRaise) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 1, budget)?;
    let Some(exc) = found else {
        return no_match();
    };
    let found = raise_cause(source, state, exc.end, budget)?;
    let (cause, end) = match found {
        Some(hit) => (Some(hit.value), hit.end),
        None => (None, exc.end),
    };
    let kind = NodeKind::Raise {
        exc: Some(exc.value),
        cause,
    };
    finish(state, kind, pos, end)
}

fn raise_cause(source: &[u8], state: &mut Parser, pos: usize, budget: usize) -> Step<NodeId> {
    if !at(state, pos, TokenKind::KwFrom) {
        return no_match();
    }
    parse_expression(source, state, pos + 1, budget)
}
```

For `statements: statement+`, the loop pushes each single statement directly into
the block. Both alternatives of `simple_stmts` share the first `simple_stmt` result.
A newline finishes a single statement. The semicolon gather starts with the same
result and builds the list. `parse_simple_stmt` retains memoization when at most
32 units of budget remain after descending.
The `parse_statement` and `parse_simple_stmts` rule entry points use `statement_list`
to return their usual `Vec<NodeId>`.

```rust
pub(super) fn parse_statements(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<Vec<NodeId>> {
    let budget = descend(state, pos, budget)?;
    let empty = Sequence {
        items: Vec::new(),
        end: pos,
    };
    let sequence = repeat_statement(source, state, budget, empty)?;
    if sequence.end == pos {
        return no_match();
    }
    matched(sequence.items, sequence.end)
}

enum Statements {
    One(NodeId),
    Many(Vec<NodeId>),
}

fn statement_list(found: Step<Statements>) -> Step<Vec<NodeId>> {
    let Some(hit) = found? else {
        return no_match();
    };
    let nodes = match hit.value {
        Statements::One(node) => singleton_seq(node),
        Statements::Many(nodes) => nodes,
    };
    matched(nodes, hit.end)
}

fn repeat_statement(
    source: &[u8],
    state: &mut Parser,
    budget: usize,
    sequence: Sequence,
) -> Result<Sequence, ParseError> {
    let mut sequence = sequence;
    loop {
        let found = statement_batch(source, state, sequence.end, budget)?;
        match found {
            Some(hit) if hit.end > sequence.end => {
                match hit.value {
                    Statements::One(node) => sequence.items.push(node),
                    Statements::Many(nodes) => {
                        sequence.items = seq_extend(sequence.items, &nodes);
                    }
                }
                sequence.end = hit.end;
            }
            Some(_) | None => return Ok(sequence),
        }
    }
}
```

A lookahead (`named_expression: assignment_expression | expression !':='`): the lookahead tests a
token after the match and never moves the position.

```rust
pub(super) fn parse_named_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let found = parse_assignment_expression(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    expression_without_walrus(source, state, pos, budget)
}

fn expression_without_walrus(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = parse_expression(source, state, pos, budget)?;
    let Some(hit) = found else {
        return no_match();
    };
    if at(state, hit.end, TokenKind::ColonEqual) {
        return no_match();
    }
    Ok(Some(hit))
}
```

A cut (`assignment_expression: NAME ':=' ~ expression`). After the cut a failure returns
`no_match()` from the whole rule instead of trying a later alternative. This rule has one
alternative, so the cut has no code of its own; a rule whose cut precedes a later alternative
(`for_stmt`, `for_if_clause`) has none either, because the later alternative cannot start where the first
reached the cut. A forced token (`&&':'`) is the helper `forced(state, pos, kind)` in `parser.rs`: it
returns `Ok(pos + 1)` when the token is there and `Err(ParseError::InvalidSyntax { offset })`, the
start of the token at `pos`, otherwise; `else_block` uses it, and `Agrees` maps that error to the
specification's `.error`, offsets unchecked.

```rust
pub(super) fn parse_assignment_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if !at(state, pos, TokenKind::Name) || !at(state, pos + 1, TokenKind::ColonEqual) {
        return no_match();
    }
    let found = parse_expression(source, state, pos + 2, budget)?;
    let Some(value) = found else {
        return no_match();
    };
    let target = store_name(state, pos)?;
    let kind = NodeKind::Expr(Expr::NamedExpr {
        target,
        value: value.value,
    });
    finish(state, kind, pos, value.end)
}
```

`parse_star_expression` descends and calls `memoized` for a leading `*` or when at most
32 units of budget remain. Its alternatives are in `star_expression_raw`. Otherwise the
only possible alternative is `expression`, which has its own memo slot.

```rust
pub(super) fn parse_star_expression(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    if budget > 32 && !at(state, pos, TokenKind::Star) {
        return parse_expression(source, state, pos, budget);
    }
    memoized(source, state, pos, budget, Memoized::StarExpression)
}

pub(super) fn star_expression_raw(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let found = starred(source, state, pos, budget)?;
    if let Some(hit) = found {
        return Ok(Some(hit));
    }
    parse_expression(source, state, pos, budget)
}
```

The grammar gives `sum` as `sum '+' term | sum '-' term | term`. The implementation
parses the first term and folds complete operator and operand pairs from the left.
A missing right operand leaves the longest complete prefix in place. Errors propagate.
The same loop serves all six binary levels from `bitwise_or` through `term`.
Only `bitwise_or` caches its final result. The inner five levels need no memo slots.

```rust
#[inline]
pub(super) fn parse_sum(
    source: &[u8],
    state: &mut Parser,
    pos: usize,
    budget: usize,
) -> Step<NodeId> {
    let budget = descend(state, pos, budget)?;
    let first = parse_term(source, state, pos, budget)?;
    binary_more(source, state, (pos, first), budget, BinaryLevel::Sum)
}
```

A comparison reuses its first operand if no comparison pair follows. With at most
one unit of budget, it still attempts the pair to preserve the depth error. A conditional
expression reuses the body if its tail fails to match. The body calls `disjunction_raw`
after descending. Other uses of `parse_disjunction`, including the condition after `if`,
still use the memo table. The deepest accepted input tests pass with a 1 MiB debug
thread stack at `MAX_DEPTH` 1200 using the workspace dev profile.

`simple_stmt_raw` skips directly to the keyword statements when the current token
cannot start an assignment, a type alias or a starred expression. The 19 possible
starters include `Name` for soft keywords and `Star` for unpacking. With at most
32 units of budget left, it tries all alternatives in grammar order. This leaves
room for the original depth checks. For example, `pass` needs 19 units here
because the parser first tries to read an expression.

After descending with more than 32 units left, `parse_star_target` goes straight to
`parse_star_atom` for a name followed by none of `.`, `(` or `[`. At that position
`parse_single_subscript_attribute_target` returns no match. Both use the same test for
possible continuations as `primary`. Near the depth limit they keep the full target rules.

`parse_assignment` and `repeat_assigned_target` first look for a logical newline
within 32 tokens. At the start of an assignment the parser skips trying a target
when no colon, `=` or augmented assignment operator precedes that newline.
Inside the chain of assigned targets, only `=` can extend the chain. For example,
the colon in `a = b[1:]` no longer causes a speculative target parse of `b[1:]`.
The scan stops after 32 tokens of lookahead to bound the work on long chains.
With at most 600 units of budget left, the parser still tries the targets so that
deeply nested inputs retain the original depth checks and memo entries.

`parse_arguments` returns no match at a closing parenthesis and `expression_raw`
does the same at a closing parenthesis, bracket or brace when more than 32
units of depth remain. Both retain the full path at lower budgets. A call
still consumes the closing parenthesis itself. In `parse_kwargs`, the first two
alternatives share a gather of keywords and starred arguments. If no second
group follows, return the first group with its original end position so the
caller can still consume a trailing comma.

With more than 32 units of budget left, `argument_item` skips the positional
alternative when a name is followed by `=`. To rule out a generator,
`parse_genexp` uses the same test immediately inside the opening parenthesis.
The single-argument cache also excludes `=` after the first token. The grammar
proofs in `ArgItem.lean` and `KeywordArgument.lean` use `PrimaryExpression.keyword_name`
to show that the expression stops just before the equals sign. Both `==` and `:=`
keep their original parsing paths.

`strings_raw` calls `parse_string` directly for a plain `String` token unless
another `String` or `FstringStart` follows. A lone constant needs no temporary
list of parts. Joined strings and templates still use `strings_full`.

`expression_raw` tries `parse_primary` directly unless the next token is `await`,
`not`, `+`, `-` or `~`, or fewer than 16 units of budget remain. It deducts the
14 units that the full precedence rules would spend before calling `parse_primary`.
A comma, logical newline, colon or closing bracket ends the expression. For other
tokens, `expression_full` reuses the memoised primary and handles operators and
conditional expressions. Keep the `bitwise_or` cache for starred expressions,
where reusing a match can determine whether a deeply nested input fits the budget.

The compiler inlines `memoized` and `memo_dispatch` so a caller with a fixed
`Memoized` variant can read a fixed slot and call the rule directly on a miss.

A new rule that stores a result or grows a seed in the memo table adds a `Memoized` variant and arms in `memo_index`,
`memo_dispatch`, `first_round` and `stop_growth`. For a new slot in `ExtraRow`, update
`ExtraRow.slots`, its initializer in `promote`, the row size test, `emptyExtra` and `memo_index_lt`.
Keep indices in declaration order. `lean/Proofs/Parser/MemoRow.lean` proves that they agree with
the constructor indices, are distinct and fit in the row. Add the `specRule` arm in
`lean/Proofs/Parser/Bridge.lean` and update `rank`. `Spec.Rule.memoised` and `Spec.Rule.leftRecursive` are generated from `python.gram`
(see The grammar in Lean). The Rust parser skips caching for nine reachable rules marked
`(memo)` in the grammar. They are `arguments`, `block`, `type_param`, `factor`, `await_primary`,
`conjunction`, `inversion`, `tstring` and `star_pattern`.
The last six take the ordinary `descend` path and call their rule bodies directly.

Every rule is written and proved, so `pending_functions.txt` and `pending_proofs.txt` are empty. They stay as files and `make grammar` still reads them: a required rule with no `parse_<rule>` function must be listed in `crates/seedbed_python/grammar/pending_functions.txt`, and a required rule with no `theorem parse_<rule>_spec` in `pending_proofs.txt`. Names are only ever removed.

The depth budget. `MAX_DEPTH` (see Parser above) bounds the stack only if every function on a
recursion cycle of the call graph calls `descend`, or sits a constant number of frames below one
that does. The proofs rely on more: `Agrees` excuses `TooDeep` against the specification at fuel
`b / 2`, which holds only while one level of rule calls in the specification costs at most two
`descend` calls in Rust (today a rule plus `unary` or `conditional`, the `+ 2` in
`parse_factor_step`). A new cycle that needs more must stop and be reported; never change the
fuel fraction or the statement to fit it. A rule that joins a cycle, or makes a new one, needs a
new measurement: the debug stack
cost of one level of the new cycle against a 2 MiB thread. There is no committed probe; measure
with a throwaway test that parses the deepest accepted input of the cycle on a default test
thread, then set `MAX_DEPTH`, `ACCEPTED` and the counts in
`deepest_accepted_prefix_chains_fit_a_default_thread` in `parser.rs`, and the figures in Parser
above.

`rank` (`lean/Proofs/Parser/Step.lean`). Every rule has a rank, and a rule must rank
above every other rule it can call at its own position without consuming a token (`sum` 30 above
`term` 29, `atom` 24 above `group` 23, `arguments` 47 above `args` 46, `kwargs` 45 and
`kwarg_or_starred` 44). A
left-recursive rule's call to itself is exempt: it reads its own seed. `attr` and `name_or_attr`
call each other at one position; `rank` gives `attr` 23 and `name_or_attr` 24, so the unseeded
`RuleSpec` of `name_or_attr` excludes an `attr` seed, and `attr`'s round uses `SeededSpec` for it
(`AttrBase.lean`). `SeedsFit` is unchanged. The memo proofs use it: a rule never finds another rule's seed by mistake, because seeds on the stack
at the same position belong to rules of higher rank. Give each new rule its rank when it
is added.

## The grammar in Lean

`lean/Spec/Grammar.lean` is generated by `tools/gen_lean_grammar.py` from
`crates/seedbed_python/grammar/python.gram`; never edit it by hand. `make generate` rewrites it and
`make generated` fails when it is stale. The script reads the rules with `read_rules` and
`required` from `tools/check_grammar.py`, so it covers the same 199 rules as `make grammar`, and
writes:

- `Spec.Rule`, an enumeration with one constructor per required rule, in grammar order;
- `Spec.Body.<rule> : Peg Rule` for each, and `Spec.Rule.body` mapping each rule to it;
- `Spec.Rule.leftRecursive` (the left-recursion leaders), `Spec.Rule.leader` (for a rule in a
  left-recursive cycle the leader of that cycle, `some .attr` for `attr` and `name_or_attr`,
  `some .sum` for `sum`; `none` for every rule in no cycle) and `Spec.Rule.memoised` (`(memo)`),
  with one arm per rule;
- `Spec.Rule.all`, the list of every rule in grammar order, `Spec.Rule.count`, its length (199),
  and `Spec.Rule.rank : Rule → Bool → Nat`, the grammar fact behind `grammar_fuel_enough` (see
  Fuel and seeds below).

The mapping, in `lean/Spec/Peg.lean` terms:

- A rule is `rule [[...], ...]`, a `choice` of one `seq` per alternative. Actions and item names
  are dropped. An alternative that mentions an `invalid_*` rule anywhere, inside a group too, is
  dropped. Pegen guards with `p->call_invalid_rules`, and so skips in its first pass, only an
  alternative whose single item is an `invalid_*` rule; see Known differences below for the one
  required alternative this drops that pegen tries.
- A group `( ... )` stays inline (pegen's generated sub-rules are not rules): one alternative of
  one item is that item, of several items a `seq`, several alternatives a `choice`. `[e]` and `e?`
  are `opt`, `e*` `star`, `e+` `plus`, `s.e+` `gather s e`, `&e` `ahead`, `!e` `notAhead`, `~`
  `cut`, `&&':'` `forced .Colon`. Pegen accepts `&&` before any item, but the required rules
  force only the token `':'` (`else_block`, `try_stmt`, `finally_block`), so `Peg.forced` keeps
  a token kind and the script refuses to force anything else.
- A single-quoted keyword is its token kind (`'pass'` is `tok .KwPass`), a double-quoted word a
  soft keyword (`"type"` is `soft (word "type")`), an operator the `TokenKind` whose name matches
  its `Grammar/Tokens` name (`'**='` is `DOUBLESTAREQUAL`, `tok .DoubleStarEqual`; `"!"` is
  `tok .Exclamation`). `NAME`, `NUMBER`, `STRING`, `NEWLINE`, `INDENT`, `DEDENT` and the
  `FSTRING_*` and `TSTRING_*` names are their kinds, `ENDMARKER` is `EndOfFile`.
- `TYPE_COMMENT` is `never` (`choice []`), which never matches: CPython parses with
  `type_comments=False` and its tokenizer then never produces the token, nor does seedbed's.
  `[TYPE_COMMENT]` is `opt never`, which always matches nothing.
- Left-recursion leaders are computed as pegen's `compute_left_recursives` does, on the whole
  grammar, `invalid_*` rules included: the graph of rules each rule can call before consuming a
  token (through nullable items, with pegen's `NullableVisitor`: lookaheads, `&&`, `opt` and `*`
  are nullable, `~`, `+`, `s.e+`, tokens and keywords are not, a rule is when one of its
  alternatives is), its strongly connected components, a component of one rule
  when the rule calls itself, and for a larger component the smallest name lying on every cycle.
  The leaders are `dotted_name`, `attr`, `bitwise_or`, `bitwise_xor`, `bitwise_and`,
  `shift_expr`, `sum`, `term`, `primary` and `t_primary`. The only mutual left recursion is
  `attr` and `name_or_attr`; `attr` leads, and `name_or_attr` is a plain rule, as in pegen.
  Dropping the `invalid_*` alternatives first gives the same leaders.

Fuel and seeds in `lean/Spec/Peg.lean`. `run g src toks n seeds p r` spends one unit of fuel `n`
per rule call and nothing else: `exec` has no fuel, lookaheads, `opt`, `forced` and `cut` cost
nothing, and repetitions (`iterate`, for `star`, `plus` and `gather`) and the seed-growing rounds
(`growLoop`) are bounded by `toks.length + 1` steps, which never runs out because both continue
only while the position or the end moves right and positions stay at most `toks.length`
(`run_fits`). So running out of fuel means nesting deeper than the fuel. `seeds : Seeds R V` is
the list of seeds of the leaders being grown on the call stack, `(rule, position, best so far)`,
newest first, as pegen keeps them in its memo keyed by rule and position. A `ref` to a rule that
has a seed at that position returns the seed (`seedFor`); any other `ref` calls `run` with the
caller's seeds, and `run` keeps only the seeds of the callee's cycle (`Grammar.keep`: the seeds of
`g.leader r`, none when the callee is in no cycle). A leader adds its own seed and grows; every
other rule runs its body once. `parseRule` starts with no seed. So `name_or_attr`, called while
`attr` grows at the same position, reads `attr`'s seed, as in pegen; and a rule outside the cycle
never sees it, which is pegen's result too, because a rule reachable at the same position from a
leader, and reaching that leader back at the same position, is in its cycle. Dropping the seeds
of other cycles also keeps the kernel's evaluation of `Examples.lean` fast: a callee outside every
cycle runs with the literal `[]`, so the kernel shares its result across the rounds of a growth.

The fuel is enough (`lean/Proofs/Grammar.lean`). `Spec.pythonGrammar` (in `lean/Spec/Actions.lean`) is a plain definition: every rule with its `python.gram` body, and `Spec.fuelBound n` is `(n + 1) * Rule.count`:

```lean
theorem grammar_fuel_enough (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    (run pythonGrammar src toks fuel [] p r).isSome = true

theorem grammar_fuel_stable (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    run pythonGrammar src toks fuel [] p r =
      run pythonGrammar src toks (fuelBound toks.length) [] p r

theorem parseRule_fuel_stable (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    (parseRule pythonGrammar src toks fuel r p).isSome = true ∧
      parseRule pythonGrammar src toks fuel r p =
        parseRule pythonGrammar src toks (fuelBound toks.length) r p
```

So from `fuelBound` on, more fuel changes nothing and "out of fuel" never decides a result. The
proof: along nested calls the position never decreases, and at one position the calls follow
`Rule.rank`, which decreases on every call that does not read a seed. `Peg.mayStay e` is false
only when every match of `e` consumes a token (a `ref` counts as possibly empty), and
`Peg.leftCalls e` lists the rules `e` can call at its start position, through items that may
stay; `exec_adv` and `exec_some` prove both against `exec`. A call is described by the rule and
one bit, `seeded`: whether the seeds the callee keeps hold a seed of its leader at that position.
`RankStep body leftRec leader rank r b` checks, for each `x` in `leftCalls (body r)`, that `x`
reads a seed (`seedAt`: `r` is a leader and `x = r`, or `b` and `x` is the leader of `r`) or that
`rank x b' < rank r b`, with `b'` the callee's bit (`modeAfter`). `rule_ranks` checks it for all
199 rules and both bits, and `rank < Rule.count`, by `decide +kernel` (plain `decide` hits the
recursion limit). The only rule whose rank depends on the bit is `name_or_attr` (2 without the
seed of `attr`, 0 with it); the largest rank is 26. `run_some` is the induction on fuel with the
measure `(toks.length - p) * K + rank r b`, and `iterate_some` and `growLoop_some` show that the
`toks.length + 1` bound of the loops is never reached. The generator computes the same
`mayStay`, `leftCalls` and bit graph in Python, takes as rank the longest path below each node,
and fails if the graph has a cycle. The theorem is about `pythonGrammar` only.

`lean/Spec/Actions.lean` is hand-written: `spineAction` gives the action of each of the 199 rules, and `Spec.pythonGrammar` is the grammar built from `Rule.body`, `Rule.leftRecursive`, `Rule.leader` and `spineAction`.
`lean/Spec/Phase1.lean` keeps the 28 hand bodies of Phase 1 as `Spec.Phase1.<rule>`, copied from
`lean/Spec/Grammar.lean` at `ce4915d` with only the parameter `{X : Type}` removed (`Rule X` is now
`Rule`), and `phase1_agrees` proves each equal to the generated `Body.<rule>` by `rfl`.

Known differences from pegen, none of which `phase1_agrees` or the fuel theorems cover:

- Duplicate parameter names are accepted wherever they sit: `ast.parse` (python3.14) accepts
  `def f(a, a): pass`, `def f(a, /, a): pass` and `def f(a, *a): pass` (and the same with keyword-only
  parameters, `**a`, lambdas and type parameters) and only the compiler's symbol table refuses them,
  in a separate pass, so the parameter rules refuse none of them.
  The orders CPython refuses with a syntax error through the grammar (`def f(a=1, b)`,
  `def f(*, **k)`, `def f(**k, a)`) are refused by the parameter rules too, since `params` only
  matches the orders `python.gram` lists, so there is no difference there.

- `case [*a, *b]` (several starred names in one sequence pattern) is accepted: `ast.parse` accepts it too and only `compile` refuses it ("multiple starred names in sequence pattern"), so the sequence pattern rules refuse nothing of the kind.

- One required alternative is dropped that pegen tries in its first pass: `dict`'s
  `'{' invalid_double_starred_kvpairs '}'` (listing, with the generator's parse of the 199 rules,
  every dropped alternative that is not a single `invalid_*` item gives only this one). Every alternative of
  `invalid_double_starred_kvpairs` ends in an action that raises a syntax error, directly or
  through `invalid_kvpair`, so in pegen the alternative either fails or raises. The spec cannot
  express a failing action, so it drops the alternative: at that position `dict` gives no match
  where pegen raises `.error`. Not observed to change which files are accepted.
- The branch rules skip `invalid_if_stmt`, `invalid_elif_stmt`, `invalid_else_stmt`,
  `invalid_while_stmt` and `invalid_block`, like every `invalid_*` alternative; each only raises
  "expected ':'" or "expected an indented block" on input the valid alternatives also refuse, so
  acceptance does not change; only the offset of `InvalidSyntax` (the start of the first statement
  that failed) differs from CPython's.
- `f"{x:\N{DIGIT ONE}a}"` is a `JoinedStr` here where CPython gives a bare `Constant` for the
  specification; the t-string version `t"{x:\N{DIGIT ONE}a}"` matches CPython. Known open
  difference of the f-string rules.
- `iterate`, for `star`, `plus` and `gather`, stops when a repetition matches without advancing,
  where pegen would loop forever. No repetition in `python.gram` can match empty, so it never
  shows.
- Rejections made by actions are not modelled by the grammar: an alternative matches whenever its
  items do. The check pass covers `_PyPegen_concatenate_strings` (`b"a" "a"`), the conversion character of
  `_PyPegen_formatted_value`, the escape errors of string decoding, `_PyPegen_checked_future_import`
  and `_PyPegen_ensure_real` and `_PyPegen_ensure_imaginary`, and the limit of 4300 digits in an
  integer literal. `_PyPegen_check_barry_as_flufl` refuses a `NOTEQUAL` token spelled `<>` (and
  `!=` under `barry_as_FLUFL`); `<>` is refused here by the grammar and `barry_as_FLUFL` is not
  supported.
- Check pass lists the remaining exceptions for `barry_as_FLUFL` and what only `compile` refuses.
- The import rules (`import_from` above all) leave the refusal of `from __future__ import <name>`
  to the check pass (`check_future_imports`). A relative level has no limit here beyond `u32`
  (`TooLarge`).
- The literal pattern rules leave to the check pass what `_PyPegen_ensure_real` and
  `_PyPegen_ensure_imaginary` refuse in `complex_number` (`check_complex_parts`): `case 1 + 2:`,
  `case 1 - 2:`, `case 1j + 2j:` and `case -1j + 2j:` are a `MatchValue` of a `BinOp` in the tree
  `parse` returns and are refused by `parse_checked`, and `literal_expr` the same.
  The other literal checks (`-None`, `+1`, `1 + -2j`, `1 + 2j + 3j`, `"a" + 1j`) are grammar
  refusals made here too, and `ast.parse` accepts an f-string or t-string literal pattern, so
  that is no difference.
- The match rules make no refusal of their own: `CHECK_VERSION` is dropped, `case x as _:`,
  `case 1 as 2:` and the other `invalid_*` refusals are the grammar's (the target is
  `pattern_capture_target`). `as_pattern` takes the name of a `MatchAs`
  from the last token of its target, `node_range(end - 1, end)`, so it is right only while
  `pattern_capture_target` is one `NAME` token, as the grammar says.
- The spec has no memoisation, so evaluating it is exponential in the worst case. It serves the
  proofs and the small `Examples.lean`, not differential testing on large inputs.

## Proof template

Every written rule has its `parse_<rule>_spec`: `lean/Proofs/Parser/Assembly.lean` proves, by
strong induction on the budget, `AllSpec` (199 fields, one per rule) from the step lemmas, and
each `parse_<rule>_spec` is a field of `allSpec`, under `Room toks` where the rule needs it. The specification is the single grammar `Spec.pythonGrammar`; no theorem is parameterised over the bodies of rules. The whole-file statements are `parse_file_correct`,
`tokenize_then_parse_correct` and `parse_file_no_too_deep` (`File*.lean`). Known gaps are listed at
the end of this section.

Convention C asks of every rule that it returns, that the arena only grows, that the
memo stays correct and that the result equals the specification's. A finished `parse_<rule>_spec`
states the rule's
`RuleSpec toks src .<rule> parse_<rule> b` for every budget `b`, or its variant `ListSpec`,
`StmtSpec`, `FileSpec` (`ListSpec.lean`), `PairSpec` (`CmpPairs.lean`), `ArgsSpec`
(`PrimaryCallDef.lean`); the variants differ in the result type and the end conditions only. Only
such a theorem takes the rule off `pending_proofs.txt` (`make grammar` checks the name only, so
this is a rule for reviewers).

What is proved for the parser, by shape:

- Every function returns (all shapes): `parse_total` in `lean/Proofs/Parser/Total.lean`.
- Step lemmas, which prove `RuleSpec` of a rule from `RuleSpec` of its callees at the budget it
  calls them with, one per written rule, named `parse_<rule>_step` (the templates by shape are
  below). `pass_stmt` also has the older `parse_pass_stmt_spec`, which needs no hypothesis and
  no induction because it calls nothing, and `parse_pass_stmt_rule_spec` in `RuleSpec` form.

Do not copy this older form: it is not `RuleSpec` and works only for a rule that calls nothing.
New rules go through a step lemma; the `RuleSpec` form of `pass_stmt` is
`parse_pass_stmt_rule_step` in `PassStmt.lean` (46 lines). The older statement, kept because it is
in use (proof in `lean/Proofs/Parser/Pass.lean`):

```lean
theorem parse_pass_stmt_spec 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser) (pos b : Usize)
    (seeds : Seeds) (hg : Good toks s) (hr : Room toks)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val) :
    statement.parse_pass_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      Agrees (specSrc src) (specToks toks) .pass_stmt pos.val (b.val / 2) (viewOf s') r ⦄
```

`Agrees` (`Bridge.lean`) ties a Rust result to the specification at fuel `b / 2`:

```lean
def SpecAns (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p : Nat) (o : Spec.Outcome Spec.Value) : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → Spec.parseRule Spec.pythonGrammar src toks n rule p = some o
```

```lean
def Agrees (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok none => SpecAns src toks rule p .noMatch
  | .Ok (some hit) => ∃ v, SpecAns src toks rule p (.matched (.node v) hit.«end».val) ∧
    Means nodes hit.value v
  | .Err (.InvalidSyntax _) => SpecAns src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule Spec.pythonGrammar src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big
```

`View` (`Basic.lean`) is what the meaning of a node depends on: the arena's `nodes`, `lists`,
`cmp_operators`, `optional_lists` and `identifiers` as plain lists, `viewOf s` for a parser state. `Grow` says the memo keeps its
length and each of the five lists of the view only grows at its end (`View.Sub`), so `Means`
survives every later push (`Means.grow`). `View.Big` is that one of the five is longer than
`U32.max`, which is when `TooLarge` comes back. `meaning` (`Bridge.lean`) reads a `NodeList`
with `slice`, which fails unless all `len` entries are there, so a meaning found stays the same
when the lists grow. A step lemma that adds a node gets `viewOf s' = (viewOf s).push node` from
`finish_range` or `add_node_next`, and a `_means` lemma over `l.push node`.

A step lemma proves `RuleSpec` (`Step.lean`), the convention C statement for a rule that returns a
`NodeId`:

```lean
def RulePost (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    Agrees (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)
```

```lean
def RuleSpec (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (rule : Spec.Rule) (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length → MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => RulePost toks src seeds rule pos (b.val / 2) s r s' ⦄
```

The left-recursive shape (`parse_sum_step`, `Sum.lean`, 659 lines; `Shift.lean` is the 40-line
template, see below). The seed-growing loop itself is `left_recursive_step` in `Grow.lean`, shared
by every left-recursive rule, which matches Rust's `grow_loop` with `Spec.growLoop`:

```lean
theorem parse_sum_step 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec toks src .term expression.parse_term c) :
    RuleSpec toks src .sum expression.parse_sum b := by
```

`FirstRound.lean` proves that dispatch on the initial failed seed reduces to the base alternative
for `primary` and `t_primary` when the budget is positive. `StopGrowth.lean` proves that without
a matching primary suffix the grammar would retry the base alternative.
The primary proof also handles the `genexp` alternative, which begins with a rule reference
after the seed and requires an opening parenthesis. `FirstHit` in `Grow.lean` records
that alternative's original result and shows its end cannot exceed the current seed's end.
This justifies stopping without another dispatch in both versions of the loop proof.

For a memoised rule, `memo_rule_step` handles lookup and storage. The step lemma supplies the
dispatch equality and the proof for the rule body. Here is `parse_star_expression_step` from
`lean/Proofs/Parser/StarExpression.lean`.

```lean
theorem parse_star_expression_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec toks src .bitwise_or expression.parse_bitwise_or c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c) :
    RuleSpec toks src .star_expression expression.parse_star_expression b := by
  rw [parse_star_expression_eq]
  exact memo_rule_step toks src .StarExpression expression.star_expression_raw star_expression_dispatch_eq b
    (fun c hc => star_expression_raw_step toks src hr c (hB c hc) (hE c hc))
```

The cut shape (proof: `lean/Proofs/Parser/Assign.lean`, `parse_assignment_expression_step`; the
specification's cut is local, `Spec.execSeq` turns a failure after it into `cutFail` and
`Spec.execChoice` into a failure of the choice):

```lean
theorem parse_assignment_expression_step 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c) :
    RuleSpec toks src .assignment_expression expression.parse_assignment_expression b := by
```

Templates by shape. Each step lemma proves `RuleSpec` (or a variant) of one rule; to prove a new
rule, find its shape, copy the shortest file named, and replace the rule names, the alternatives
and the action. A rule's Rust is a shared combinator, so each file starts with `parse_<rule>_eq`
(`rfl` after `unfold`), `<rule>_body` and `<rule>_actions` (what the specification's body and
action are), then the raw step, then the wrapper. Statements are in the files named.

- Plain alternatives, no memo (`viaDescend body`): wrapper `desc_rule_step toks src R body b
  (fun c hc => <rule>_raw_step ...)` (`Memoised.lean`, `RawSpec` in `Chain.lean`). The raw step
  turns the spec's choice into `AltSpec` pieces with `raw_of_alt` and `orElse_spec`
  (`Chain.lean`: `orElse f0 fr` is Rust's try-then-fall-through, `AltSpec` is one alternative's
  specification, `Mono F0` (`Binary.lean`) that the spec's answer only improves with fuel).
  See `AwaitPrimary.lean` for two alternatives and `StarExpressionsStep.lean` for the wrapper.
  `Inversion.lean` and `Factor.lean` call themselves at `+ 2`. A cut is `Assign.lean`.
- Memoised (`memoized`, the entry is read or computed once): `memo_rule_step toks src M raw hraw
  b (fun c hc => <rule>_raw_step ...)` (`Memoised.lean`), whose `hraw` says `memo_dispatch ... M =
  raw`. See `StarExpression.lean` for `parse_star_expression_step`.
- `ExprStart.lean` proves that the alternatives skipped in `SimpleStmt.lean` fail
  for the given starting token. `AssignmentScan.lean` relates the bounded scan to
  the absence of assignment operators and colons before a logical newline.
  `AssignmentBoundary.lean` proves that the grammar then fails to match an
  assignment or another target followed by `=`.
- `PrimaryExpression.lean` proves when a primary is already a complete expression and
  relates errors to the full grammar. `Expression.lean` handles the direct result
  and the fallback to the full conditional and lambda alternatives.
- `ArgumentsRule.lean` and `Expression.lean` prove the closing delimiters rule out a
  match. `KwargsAlt0.lean` proves that one keyword gather serves both alternatives.
  `SingleString.lean` proves that the single literal and the full `strings` rule
  agree on the tree, end position and errors when the guard succeeds.
- Binary rules use `FastBinary.level_step` for direct loops and a memoised outer
  `bitwise_or`. `BinaryRound.lean` relates an operator choice to one round of the grammar.
  `BinaryLoop.lean` proves agreement and totality for the fold. `FastBinary.lean`
  instantiates these proofs for the six operator levels and the generated Rust functions.
- Left recursion, other alternatives (`primary`: `.attr`, call, subscript): `lr_stepG M toks src
  b hlr hgl hD` (`GrowG.lean`), where `hD` is `DispatchSpecG` (one round of the raw body against
  the seed `b`), built from one `seed_then_spec` per alternative that starts with the rule itself
  (`SeedAlt.lean`: `rest` is the spec's sequence after the seed, `tail` the Rust function of the
  rest, `TailSpec` its specification) and `pass_seeded` for the last. Shortest: `PrimaryStep.lean`
  (117 lines, `primary_dispatch`, `parse_primary_step`). `lr_stepG` is kept as it is; `GrowG.lean` also
  has the generalised internal combinators `DispatchSpecW` and `lr_stepW`, which `dotted_name`
  (`ImportDottedName.lean`, `parse_dotted_name_step`) uses because its raw body is one seed alternative
  and a token-built first alternative.
- Prefix token (`not x`, `await x`, `* x`, `**`): `prefix_alt` (`Prefix.lean`: `k` a `PrefixKind`,
  `mk` the node constructor, `hmk` how `Means` extends over the pushed node, `hact` the spec's
  action), used as the first alternative of the `orElse` chain; `at_prefix_spec` and
  `at_extra_spec` read the token. Callers: `Inversion.lean`, `AwaitPrimary.lean`.
- Repetition `sep.e+` after a first element: `repeat_separated_step` (`Repeat.lean`,
  statement `RepPost`; used by `BoolOp.lean` for `disjunction` and `conjunction`; `hg` ties `separated_item which` to the item function, `hI` is the
  `AltSpec` of one separator-then-item, `IterAns` the iterated spec). Separator-free
  repetition: `repeat_pairs_step` (`CmpLoop.lean`, 139 lines, the comparison's operator-operand
  pairs, `RepPostP`); repetition of list items: `repeat_statement_loop_step` (`ListLoop.lean`,
  158 lines, `RepPostS`). Each loop's termination measure is `toks.length - end`.
- GATHER `e (sep e)*`: `gather_step` (`Gather3.lean`, 50 lines, post `GPost`): `GStep`, the spec's
  gather step, is in `Gather.lean`; `gather_step` wraps `repeat_separated_step` with the first
  item as a `Hit` and `items0 = [first.value]`.
- OPTIONAL `[x]`, `x?`: the four answers of the optional in the spec's sequence, `opt_hit`,
  `opt_fail`, `opt_error`, `opt_none` and `lift_tok` (`Optional.lean`, 87 lines), over `SQ`, the
  spec's sequence with an accumulator; used in `Raise.lean`.
- LOOKAHEAD, negative `!tok` after a rule: `not_followed_alt` (`Lookahead.lean`, 152 lines;
  `NamedExpression.lean` calls it with `.ColonEq`). Positive on a token, `&tok`: `guard_alt`
  (`Ahead.lean`, 147 lines; `Atom.lean`). Positive on a predicate computed by Rust, `&(...)`:
  `guard_pred_alt` (`AltChain.lean`, 81 lines: the Rust test `G` returns a `Bool` that matches
  `.ahead e` succeeding or failing). A soft keyword test is `at_soft_keyword_iff` (`SoftKw.lean`:
  `at_soft_keyword source s pos word` is `true` exactly when `Spec.softAt` holds), the `G` of a
  `guard_pred_alt` (`SimpleStmtGuards.lean`, `SimpleStmtAlts.lean`).
- LIST rules (`Vec<NodeId>`: `statements`, `statement`, `simple_stmts`) and `file`: `ListSpec`,
  `FileSpec`, `StmtSpec` (`ListSpec.lean`, `HitOkL`, `AgreesL`). `StatementBatch.lean` defines
  `ListFn` and `viaDescendL`. It proves that pushing a single node has the same result
  as extending the block with a singleton list. The combinators are the
  list versions of the plain ones: `orElseV`, `AltSpecV`, `last_specV` (`ListBase.lean`),
  `raw_of_altV`, `desc_list_step` (`ListBase2.lean`), `CollectsL`, `plusN_*`
  (`ListRepeat.lean`). Shortest: `ListStatements.lean`, 134 lines: `parse_statements_step := ...
  desc_list_step toks src .statements statementsBody b (fun c hc => statements_raw_step ...)`.
  `file` is `ListFile.lean`, `statement` is `ListStatement.lean`.
- Assembly. `AllSpec toks src b` (`Assembly.lean`) has one field per rule, of the spec kind of that rule (`file : FileSpec`, `statements`, `statement`, `simple_stmts : ListSpec`, the rest `RuleSpec` or a variant). `allSpec` is the strong induction on `b.val`: each field is usually `parse_<rule>_step toks src b hr` (`group` and `named_expression` take no `hr`; `pass_stmt` uses `parse_pass_stmt_rule_step`) followed by one argument per callee, `(fun c h => (ih c (by scalar_tac)).<callee>)`, and `parse_<rule>_spec` is `fun b => (allSpec toks src hr b).<rule>`. A change of a rule means its step lemma, the `allSpec` tuple, its `rank`, its `_total` lemma with its `Returns` or `AllD` entry in `Helpers.lean`, and the arm of `spineAction` in `Spec/Actions.lean`; `Body.<rule>`, `Rule.leftRecursive` and `Rule.memoised` are generated and need nothing.

Totality of a descending function, and of a loop, from `Total.lean`:

```lean
theorem parse_sum_total (toks : alloc.vec.Vec token.Token) (b : Usize) (hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length) :
    expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold expression.parse_sum
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total
```

```lean
@[step]
theorem repeat_separated_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser)
    (which : Separated) (q : Sequence) (hg : Good toks s) (hD : AllD toks b) (hr : Room toks)
    (hq : SeqOk toks q) :
    repeat_separated_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold repeat_separated_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac
```

The method for the mutual group:

- The measure is the budget. Every rule calls `descend` before any call, so its callees run at a
  smaller budget; the proofs are a strong induction on `b.val`. Loops are measured by
  `termination_by Usize.max - end`, because they continue only when the end moves right.
- Totality. `AllD toks b` bundles, at one budget, the totality statement (`Good`, `Grow`,
  `HitOk`) of the descending functions on the recursion cycle of the first `mutual` block of
  `Funs.lean` (320 `partial_fixpoint` definitions), `conditional` and `unary` among them. `file`,
  `simple_stmts` and `pass_stmt` are not on a cycle and are proved after it. The cycle through
  `statements`, `statement`, `compound_stmt`, `block` and the compound statement rules is a second
  `mutual` block (55 definitions) with its own bundle `AllD2` (`BranchTotal.lean`), whose proofs call `AllD` of the first. A function joins `AllD` when it is
  on the cycle. Each `<f>_total` takes `ih : ∀ b' < b, AllD toks b'`, steps over `descend`, obtains
  `AllD` at the smaller budget from `ih`, and closes the body with `auto_total` (`step*`); the
  calls reach the induction hypothesis through the `@[step]` lemmas `<f>_of`, which read a field
  of `AllD`. Functions that do not descend (the `_raw` bodies, helpers, loops, `memoized`,
  `grow`) get one lemma each under `hD : AllD toks b`, proved in call-graph order before their
  callers. `allD` is the induction, and `parse_total` gives `Returns toks b`, the totality of every function of the two blocks.
  Most of these lemmas are mechanical and alike: write a new one by copying its neighbour.
- Correctness. A step lemma assumes `RuleSpec` of each callee at the budget it is called with
  (`c.val + 1 = b.val`, or `+ 2` when a helper descends in between) and proves `RuleSpec` of the
  rule at `b`. `allSpec` (`Assembly.lean`) is the induction that assembles the step lemmas into
  the `parse_<rule>_spec` theorems (Assembly, above).
- `Good` includes `MemoTable.Valid`. The logical link is zero for a direct row and
  one plus the stored index otherwise. `MemoLayout.lean` proves that each nonzero link
  is in bounds, belongs to one position and fits in `u32`. `MemoCode.lean` and
  `MemoDirect.lean` cover direct encoding, decoding and updates. `MemoTable.val` gives the
  logical rows with all 14 slots. `MemoExtra.lean` proves that allocating an extra row
  preserves every logical slot. `MemoRead.lean` and `MemoWrite.lean` prove that a read
  returns the selected entry and that a write preserves every other rule and position.
- The memo invariant is carried in `RuleSpec`'s hypotheses and `RulePost`. `MemoCorrect src
  toks seeds nodes memo` carries the token bound from `Room`. Together with `MemoFits` or
  `HitOk`, it proves every stored end fits below both reserved values. Every memo entry
  is `Unknown` or the specification's answer
  (`EntryOk`), except entries in `seeds`, which hold the current seed of a left-recursive rule
  being grown there (`SeedOk`). `Seeds` is the set of those seeds, the growing calls on the stack;
  `addSeed` adds one around a dispatch. `SeedsFit rule seeds pos`: every seed is at an earlier
  position, or at `pos` for a rule of higher `rank`, so `SeedsFit.none_at` shows that the rule's
  own entry is not a seed. `MemoSolid`: a memoised match never ends right after a layout token.
  `IfOk r P`: `MemoCorrect` and `MemoSolid` are promised only when the result is `Ok`; an `Err`
  ends the parse and the memo is never read again. The Rust `Seeds` live in the proofs only; the
  specification's `Agrees` and `SpecAns` read `parseRule`, which starts with no seed. One round
  of a leader's growth is `roundOf` (`StopGrowth.lean`), its body run with the seed list
  `[(rule, pos, best)]`; a callee outside the leader's cycle gets back to `parseRule`'s empty list
  through `Spec.run_drop`, so its `RuleSpec` applies unchanged. A
  callee inside the cycle (`name_or_attr` for `attr`) sees the seed and uses `SeededSpec`
  (`AttrBase.lean`), a variant that states it.
- The specification is the single grammar `Spec.pythonGrammar`, with the bodies, left recursion, leaders and actions of every rule. No theorem is parameterised over the bodies of rules; every callee of a step lemma is a written rule, and `allSpec` supplies each callee's `RuleSpec` from the induction.

Known gaps:

- `Room` assumes `U32.max < Usize.max`, a `usize` wider than 32 bits.
- `Room` also says `3 * tokens.length <= U32.max`: `start_parser` refuses a token list of more than `MAX_TOKENS` (1431655765) significant tokens with `TooLarge`, which `FileAgrees` leaves unconstrained. It makes the dot count of `import_from` (at most 3 per token) fit in `u32`, so `skip_dots` and `level_of` never fail inside a rule and `Agrees`' `TooLarge` clause (`nodes.Big`) is not needed for them.
- `finish` and `end_offset` end a NON-empty match at the end of token `end - 1` even when that token
  is layout (`Dedent`, `Newline`, `EndOfFile`), whereas `Spec.extra` and CPython end a node at the
  last non-layout token. The two agree while no written rule ends on layout; they diverge once one
  does. `block` ends on `Dedent`, and so do the compound statements that contain one: they are
  built with `finish_solid` (`parser/action.rs`), which gives the node the range from the start of
  token `start` to `last_solid_end(state, end, start)` and returns `matched(node, end)`, where `end`
  is the index after the block's `Dedent`. `finish` itself was not changed (it has many proof
  callers): it is safe for every rule that uses it because none of them ends on layout. A
  compound-statement rule must use `finish_solid`, and the proofs of `if_stmt`, `elif_stmt` and
  `while_stmt` need a lemma that the node's range is `Spec.extra` (`last_solid_end_exact`,
  `solidStop`) where the `finish` lemmas give `end_offset`. `Solid`/`MemoSolid` stay as they are,
  because no memoised rule ends on layout: `block` is not memoised in Rust.
- `block` is memoised in the specification (`Rule.memoised`) but not in the Rust, as `arguments`.
  Without a memo, the specification's two alternatives of `if_stmt` and `elif_stmt` parse the same
  `'if' named_expression ':' block` twice, which is exponential in the nesting (x1.8 a level, 53 ms
  at 18 nested `if`). The Rust parses the head and the block once, then tries `elif_stmt`, and builds
  `If` with `orelse = [elif]` if it matches; otherwise it tries `[else_block]`. That is the two
  alternatives of the specification, because the block parse is deterministic and a forced-token
  error of `elif_stmt` or `else_block` propagates in both. The step lemma has to show that equality.
- An `elif` chain is recursive (`elif_stmt` calls itself), one budget unit a link, so a chain of
  more than 771 `elif` (770 with a final `else`) is `TooDeep`, where CPython accepts 1000 and more.
- `Agrees` excuses `TooDeep` when the specification runs out of fuel at `b / 2`. The
  specification's fuel counts only nested rule calls (see Fuel and seeds under The grammar in
  Lean), and the Rust spends budget only in `descend`, never per round of `grow` or per item of
  `repeat_separated`, so the excuse holds only for inputs nested deeper than about `b / 2` rule
  levels. `grammar_fuel_enough` shows that the specification on the full grammar never runs out
  at fuel `fuelBound n = (n + 1) * 199` for `n` tokens, but the Rust budget is a constant
  (`MAX_DEPTH`), so for `b / 2 < fuelBound n` an excused `TooDeep` can still stand where the
  specification, given more fuel, has an answer; `parse_file_no_too_deep` is that excuse at
  `MAX_DEPTH / 2`. Closing it needs a Rust budget that grows with the token count, or a depth bound
  on the specification's nesting tighter than the token count.
- `FileAgrees` (`File.lean`): an `Ok` tree has a root that means `.module ns` where the spec's
  `file` matches `.module ns` ending right after an `EndOfFile` token of the significant tokens;
  `InvalidSyntax` only where the spec says `noMatch` or `error`; `TooDeep` only where the spec at
  fuel `MAX_DEPTH / 2` has no answer. It says `True` for `TooLarge` (the public result carries no
  arena, and an existential over parser states would be vacuous; excluding it needs a bound on the
  nodes built as a function of the token count, which left-recursive growth makes nontrivial). It
  does not promise that the match consumes every token (only that it ends after an `EndOfFile`;
  the tokenizer puts one only last). `Spec.isSignificant` drops `ByteOrderMark` as
  `significant_tokens` does.
- The offset of `InvalidSyntax` is the start of the first unparsed statement, not CPython's
  furthest token; the refusal pass computes it (`FileRefusal.lean`) and the spec says nothing about
  it.
- `Means` does not check `Arg.arg` (the identifier range) or the fields of `Arguments` beyond what `meaning` reads and the node spans; `Node.arg` now takes the annotation node and `Means` checks it (`param` and `param_star_annotation` build `Arg` nodes with an annotation, `Spec.paramAction`), the Rust leaves `type_comment` as `None`.
- `Means` checks an `If` and a `While` by their test, their body, their `orelse` and their span (`Node.ifStmt` and `Node.whileStmt`: the test node, the body's nodes, the `orelse`'s nodes, `Spec.extra`). A nested `elif` is an `orelse` of one `If` node whose own span is checked. Nothing else is left to check: `If` and `While` have no other field.
- `Means` does not check `Name.id` of a dotted name (`import_from`'s module and `dotted_as_name`'s name are read from the node's range, which `meaning` maps to the span, so the range is checked, not an identifier text). For imports, the alias `name` and `asname` spans, the module span of `import_from` and its `level` (the dot count, a `Dot` token 1 and an `Ellipsis` 3) are checked.
- `Means` checks a `MatchAs` by its sub-pattern and the span of the last token of its target (not the text of the name), a `MatchSingleton` by the kind of its constant (`constantOf`: the `None`, `True` and `False` kinds, not the `Literal`'s range) and a `MatchValue`, `MatchSequence`, `MatchOr`, `Match` and `match_case` by their children and spans; `MatchAs` with no pattern (`capture_pattern`, `wildcard_pattern`) is checked by its span.
- `OpenSeqSolid` (`PatternsSolid.lean`) says the end of an `open_sequence_pattern` match is solid (`SolidEndL`), which `parse_patterns_step` needs to place the end of a `MatchSequence`; it is not part of `ListSpec`. `open_seq_solid_step` (`OpenSequencePattern.lean`) proves it from the same lemma as `parse_open_sequence_pattern_step`, over `maybe_seq_solid_step` (`MaybeSeqSolid.lean`, as `star_named_solid_step`), and `allSpec` passes it to `parse_patterns_step` directly; it is not an `AllSpec` field.
- `Means` checks a `TypeVar`, `TypeVarTuple` or `ParamSpec` by the span of its `NAME` token (not its text), its optional bound and default nodes and its span (`Node.typeVar`, `Node.typeVarTuple`, `Node.paramSpec`); `Name.id`-style text is not checked, as for the definitions.
- `Means` does not check the text of the identifier of a `FunctionDef`, `AsyncFunctionDef` or `ClassDef` (only the span of its `Name` token) nor their `type_comment`, which is always `None`. The type parameters of these nodes are checked through `meaning` of the `TypeParam` nodes (next item).
- `Means` does not check `Assign.type_comment` (the Rust leaves it `None`, and the specification's `TYPE_COMMENT` never matches), `AnnAssign.simple` beyond what `meaning` reads, the identifier text ranges of `Global` and `Nonlocal` (only the count and the existence of the slice are checked), `Name.id`, `Constant.kind` and `Module.type_ignores`, so a tree with the
  wrong identifier, kind or type-ignore list can still `Means` the spec's tree.
- The check theorems rely on `meaning` for three node kinds: `ImportFrom` (the module span and the
  level), `Alias` (the name and `asname` spans) and `Constant` (the span, and the kind only as
  string or number). `Means` does not carry `Name.id`, the text of an alias or the int, float or
  complex kind of a number, so `check_future_imports` and `check_complex_parts` read the text and
  the imaginary-ness from the source bytes of the spans, and the specification does the same
  (`textIs`, `isImaginary`). A tree whose spans are right but whose identifiers are wrong is not
  caught by `Means`, and the check pass does not look at identifiers either.
- `Spec.atomAction` lumps `Int`, `Float` and `Complex` into `.Number`, and `meaning` maps all
  three to `Number`, so the number's kind is unchecked.

## Lexical specification

`lean/Spec/Lexical/` states Python's lexical rules as Lean functions over the source bytes
(`List Nat`), following CPython 3.14's `Doc/reference/lexical_analysis.rst`, so that `tokenize` can
be proved equal to them (`tokenize_correct`). A definition that transcribes a section is
named after the section's label (`.. _identifiers:` gives `identifiers`), one that transcribes a
grammar rule after its nonterminal (`decinteger`, `NAME`); a CPython behaviour the reference does
not state is named after what it is (`end_of_number`, `leading_zeros`). The Tokens section above
says what each rule does; this section says how the Lean is shaped. Every `def`, `abbrev`,
`inductive`, `structure` and `instance` written in `lean/Proofs` lives outside the `Spec`
namespace (`Proofs.Lexical`, `Proofs.Lexical.Model`, `Proofs.Lexical.NumberCanon`,
`Proofs.Lexical.Re`), so `Spec` holds only the specification; theorems about `Spec` definitions
may stay in `Spec` namespaces for dot notation.

- A token category is a function `(s : List Nat) (i : Nat) : Except LexError Tok`: the token that
  starts at byte `i`, or the error with the constructor and offset `tokenize` returns. `Tok` is the
  parser specification's token (`Spec.Peg`), so the two specifications compose; `LexError`
  (`Basic.lean`) has the Rust constructors with `Nat` offsets.
- `Notation.lean` is the reference's grammar notation as a regular expression type `Re` (`seqs`
  for `e1 e2`, `alts` for `|`, `star`, `plus`, `opt` for `[e]`, `range` for `"a"..."z"`, `lit`,
  and `char p` for a class such as `<non-ASCII character>`), with Brzozowski derivatives:
  `Re.accepts` is membership, and `Re.longest r w` the length of the longest prefix of `w` that
  `r` accepts, the rule of "Other tokens". `Re.scanned r w` is the length of the longest prefix
  after which `r` can still match (its derivative is `live`, a syntactic check that is exact for
  rules whose character classes are not empty, proved as `live_iff` in
  `lean/Proofs/Lexical/StringRe.lean`): how far CPython reads a string it then finds
  unterminated. None of them is written from the Rust.
- A token is the longest match of the reference's grammar, then CPython's refusals, each its own
  definition. Names (`Names.lean`): `NAME` over code points, which `SourceCharacter.lean` decodes
  (`decode` keeps a candidate only when `scalar_value` holds, which refuses surrogates and values
  above U+10FFFF, and `utf8`, the encoding of RFC 3629, gives back the same bytes, which refuses
  overlong forms; `utf8 0xD800` and `utf8 0x110000` do round-trip); `xid_start` and
  `xid_continue` are membership in the union of the ranges of `lexer/xid.rs`, read from the
  generated constants `seedbed_python.lexer.xid.XID_START_0` to `XID_CONTINUE_7`: the same tables
  as the Rust, without its chunks and binary search; `name_kind` looks a name up in `keywords`.
  Numbers (`Numbers.lean`): the longest `number_as_read` (`NUMBER` or a `digitpart`), refused by
  the first of `committed base_prefix` (CPython does not back out of `0x` and an `_` after it:
  `0x` at 2), `committed exponent_sign` (nor out of a sign after `e`: `1e+` at 3),
  `underscore_between_digits`, `leading_zeros` (at the start, unless `.eEjJ` follows: `09else` is
  `09` then `else`) and `end_of_number` (CPython's `verify_end_of_number`). Operators
  (`Operators.lean`): the longest string of `OP_outside_fields`, which is `OP` without the lone
  `!`: seedbed's tokenizer refuses a lone `!` outside a replacement field, which python3.14's
  `tokenize` lets through as `OP '!'` and `compile` refuses. `<>` follows the reference, `Less`
  then `Greater`, and the parser will refuse it; CPython's `tokenize` gives one `OP '<>'`, which
  `compile` accepts after `from __future__ import barry_as_FLUFL` (`1 <> 2` compiles on
  python3.14) and refuses otherwise. That difference is intended: seedbed does not support
  `barry_as_FLUFL`.
- `Examples.lean`: 81 examples and 3 theorems, by `decide` or `decide +kernel`, accepted and
  refused for every category. All 81 were run through python3.14: 48 give `tokenize`'s token, 29
  refusals are refused by `compile` (10 also by `tokenize`, which skips CPython's literal and
  identifier checks), and 4 differ from `tokenize` only as described (`<>` twice, a `€` after a
  name, bytes that are not UTF-8).
- Strings (`Strings.lean`, "String and Bytes literals"): `stringprefix`, `fstringprefix`,
  `tstringprefix` (any letter case), `string_quote`, `shortstring`, `longstring`, `stringitem`,
  `longstringitem`, `stringchar` and `stringescapeseq` are `Re` over bytes. A byte at or above
  `0x80` is never a quote, a backslash or a line end, so a character's bytes are read one by one
  and whether they form characters is a refusal of its own. `longstring`'s lookahead
  `!"'''"` is written as items that may follow one or two quotes. The quote is the longest
  `string_quote` (`opening`), as CPython reads it, and chooses between `longstring` and
  `shortstring`: the longest match over both would read `'''abc` as `''`. `shortstring` and
  `longstring` are names from the 3.12 reference; 3.14 inlines both as the alternatives of
  `stringcontent`, which `Strings.lean` also defines, and gives them no name. `string_prefix` is
  CPython's prefix scan, the longest run of letters from `bBrRuUfFtT` with none repeated in any
  case; a string starts only where a quote follows it (`starts_quoted`). `strings` refuses with
  the first of `incompatible_prefix` (at the prefix: a prefix `stringprefix` does not accept,
  CPython's `maybe_raise_syntax_error_for_string_prefixes`), `held_characters` (at the byte:
  `not_utf8` in a `str`, `not_ascii` in bytes, over the bytes the reader reaches, `reach`: the
  longest match, or `Re.scanned` when there is none) and `unterminated` (at the quote).
- f-strings and t-strings (`FStrings.lean`): `FSTRING_START` and `TSTRING_START` are `Re`; the
  rest is an executable mirror of the Rust's split of CPython's tokenizer modes
  (`tok_get_fstring_mode`, `in_format_spec` and the `INSIDE_FSTRING` tests in
  `Parser/lexer/lexer.c`, `state.h`), definition by definition, and is not independent of the
  Rust. The reference gives the grammar of a replacement field but not how the tokenizer splits
  it, so the steps were written after `lexer/interpolated_string.rs`: `text_mode` mirrors
  `text_context` with `is_text`, `is_spec` and `doubles_braces`; `interpolated_text` mirrors
  `lex_text` step for step (the closing quote as `closes` and `lex_string_end`, `opens_field` as
  `opens_field` and `open_field`, `closes_field` as `closes_spec` and `close_field`, else the
  middle); `ends_middle` mirrors `text_stops`; `middle_length.go` has the `named` logic of
  `scan_text`, `skip_text_character` and `skip_escape`; `middle_refusal` mirrors
  `line_end_error`, `skip_doubled_brace`'s error and `unterminated`; `open_field` and `resume`
  mirror `open_field` and `with_part`; `fstring_start` mirrors `lex_string_start`, `quoted`
  `lex_quoted` in `lexer.rs`; `close_bracket` mirrors `lex_closing_brace`, `lex_closing_bracket`
  and `close_field`; `operators_in` mirrors `lex_operator` with `lex_colon` and
  `lex_exclamation`; `open_string_at_end` mirrors `strings_closed`. Taken from CPython rather
  than from the Rust: `MAXLEVEL` 200, `MAXFSTRINGLEVEL` 150 (refused when
  `MAXFSTRINGLEVEL ≤ open_strings + 1`, CPython's test on `tok_mode_stack_index`) and
  `MAX_EXPR_NESTING` 3; the three `Field` states as CPython's `kind` and `in_format_spec`; the
  `}}` rule `!in_field`, CPython's `cursor == 0`; and the colon rule, CPython's `:` at
  `curly_bracket_expr_start_depth`. The one representation of its own is `Stack`, one list where
  the Rust has `brackets`, `depth`, `contexts` and `context_levels`, so the proofs of Batch 12
  certify a change of representation, not behaviour found independently. `Stack` is a list of
  `Open`, innermost first: `.bracket` is an entry of `tok->parenstack`, `.string` of `tok_mode_stack`, `.field` one
  unit of `curly_bracket_expr_start_depth`, its `Field` being `expression` (regular mode inside
  the field), `format_spec` (`in_format_spec`) or `resumed_format_spec` (a specification whose
  nested field has closed: CPython clears `in_format_spec` when the nested field opens and does
  not set it again). `depth` is `tok->level`, `open_strings` the mode stack index, `open_fields`
  the fields of the innermost string. The steps are `text_mode` (whether the next token is text,
  and how it treats braces), `interpolated_text` (the closing quote, `open_field`, a `}` that
  closes a field, or `middle_token`), `quoted` (`fstring_start` or `strings`), `operators_in`
  (brackets move the stack; a `:` or `:=` right inside a field is `Colon` and starts the
  specification, as `lex_colon` does; a lone `!` is `Exclamation` only when `inside_fstring`, as
  `lex_exclamation` does) and `open_string_at_end`. These are the specification of `lex_colon`,
  `lex_exclamation`, `lex_closing_brace` and `lex_closing_bracket`, which Batch 11 left out.
  A known redundancy: `fstring_start` computes the start's length twice, as the longest
  `FSTRING_START` or `TSTRING_START` match and again through `string_prefix` and `opening`, and
  its fallback `UnexpectedByte` is unreachable from `quoted`, which calls it only on a prefix the
  prefix rule accepts with a quote after it.
- The text of a middle token is the reference's `FSTRING_MIDDLE` alternatives
  (`middle_character`, `middle_escape`, `doubled_brace`, `middle_newline`) read by
  `middle_length`, a loop with CPython's `unicode_escape` flag (the Rust's `named`, step for
  step as `scan_text`), not a longest match: they need
  lookahead (`{` against `{{`, the closing quote against more quotes, the `}` that ends `\N{...}`),
  and a longest match reads too far on `\N{{x}`, `a''''`, `a'{x}` and `\N{a}}x`. A middle is a
  token only when the loop stops where CPython does (`middle_refusal`): at the closing quote, a
  `{` that opens a field or a `}` that closes one. Otherwise a lone `}` and a line end inside a
  specification are refused at that byte, anything else (a line end in single-quoted text, the
  end of the input) at the opening quote, after a check for invalid UTF-8 in the text read.
  `middle_refusal` takes seedbed's rule (`line_end_error`, which tests `is_text`), not CPython's
  (`lexer.c`, which tests `in_format_spec` and treats the end of the input as a line end).
  Both refuse the same inputs; only the offset and the message differ, and the specification
  follows seedbed because the error offset convention is seedbed's. Two intended differences
  follow: `f'{x:abc` with no line end is refused here at the opening quote (1), by CPython as a
  line end in a format specification at 8; `f'{x:{y}a\nb}'` is refused here at the line end (9),
  by CPython as an unterminated f-string at 0, because `{y}` cleared `in_format_spec`.
- `StringExamples.lean`: 92 checks by `decide +kernel` (one by `decide`): 33 of `strings`, 45 of
  `line`, and 14 single steps at the limits (148 and 149 open strings, 199 and 200 open brackets,
  a fourth field) and on the stack. `line` is a harness for one line, not Batch 13's `tokens`: it
  skips spaces and calls `interpolated_text`, `quoted`, `identifiers`, `numbers` and
  `operators_in`, with no line structure. All 78 `strings` and `line` checks were run through
  python3.14: the 47 accepted give `tokenize`'s tokens after `tools/diff_tokens.py` joins the
  middles; the 31 refused are refused by `compile`, 27 of them by `tokenize` too. The four that
  `tokenize` lets through are `f'{x:'}`, a lone `!` and `b'é'`, described above, and `'a\rb'`,
  which `tokenize` reads as one string because its lines end only at `\n`. Offsets, 0-based,
  against `compile`'s: an unterminated string is refused here at its quote and by CPython at its
  prefix (`r'\'` 1 against 0, `f'abc` and `f'a\nb'` 1 against 0, `b'\né'` 1 against 0); a byte
  that is not ASCII in bytes is refused here at the byte and by CPython at the start, as
  `bytes can only contain ASCII` (`b'é'` 2 against 0) or, when a line end follows before the
  closing quote, as unterminated, because `strings` checks `held_characters` before
  `unterminated` (`b'é\n'` 2 against 0); a fourth nested field in `f'{x:{y:{z:{w}}}}'` is
  refused at its brace (11), by CPython at the colon before it (10); `f'{x:{y}a\nb}'` 9 against 0
  (`middle_refusal` above); and `TooManyNestedStrings` is reported at the prefix where CPython
  reports the quote. Every other refused example has CPython's offset.
- Batch 12's proofs show `lex_string`, `lex_string_start`, `lex_text`, `lex_operator` and
  `strings_closed` equal to `strings`, `fstring_start`, `interpolated_text`, `operators_in` and
  `open_string_at_end` through a map from the Rust's `brackets`, `depth`, `contexts` and
  `context_levels` to one `Stack` (Status, Proved). Since `FStrings.lean` mirrors the Rust's
  steps, these proofs show that the one-list `Stack` represents the Rust's state, not that the
  steps agree with a description written apart from the Rust.
- Line structure (`LineStructure.lean`) and the source checks (`Encoding.lean`), each definition
  named after its section or grammar rule. Declarative: `newline` (`Strings.lean`, "Physical
  lines") is a line end and its width; `implicit_terminator` is that section's "the end of input
  also serves as an implicit terminator for the final physical line": the text after the byte
  order mark is not empty and does not end with a line end. `comments` is `#` and the bytes up to
  the line end, an `Re`; `whitespace` the grammar rule (space, tab, form feed); `explicit_joining`
  the `Re` of a backslash and a `newline`. `implicit_joining` holds while a bracket or a field is
  open (`0 < depth`); it decides the kind of a line end in `logical_lines` (`Newline` when no
  bracket is open and the logical line has a token, else `NonLogicalNewline`) and whether a line's
  indentation is read. Their inputs, `line_has_token` and the depth of the `Stack`, are state of
  the mirrored loop of `Tokens.lean`, so where `Newline`, `NonLogicalNewline`, `Indent` and
  `Dedent` fall is decided in that loop, not by these definitions alone. `blank_lines`: after the leading whitespace the line ends, at a line end, a
  `#` or the end of the input. `dedents_at_end` is a `Dedent` for each column on the stack above
  zero, the reference's sentence. `source_character` is any code point but NUL, and
  `lexical_source_character` decodes the source with `characters`: the first NUL character is
  `NullByte`, otherwise the first byte that does not decode is `UnexpectedByte`.
  `byte_order_mark` is the three bytes. `encodings` reads CPython's pattern
  `^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)` as plain predicates (`encoding_declaration` finds the
  leftmost `coding_at` after the `#`) on line 1, and on line 2 after a `comment_only_line`
  (`tokenize`'s `blank_re`), with lines ending at `\n` only, as `tokenize.detect_encoding` reads
  them and the interpreter does not (Tokens); the name must be accepted by
  `normal_utf_8`, an `Re` for the names CPython's `get_normal_name` folds to `utf-8`, or, without
  a byte order mark, by `utf8_alias`.
- CPython's rules that the reference does not state, each its own definition: `line_joining`
  refuses at the backslash a backslash that does not start an `explicit_joining` (the reference
  only says it "is illegal") and, through `joined_at_end_of_input`, a joining after which the input
  ends (`E_EOF` in CPython's `tok_continuation_line`). `tabsize` 8 and `ALTTABSIZE` 1 give
  CPython's `col` and `altcol`, `Column.tab_to_eight` and `tab_as_one`; `next_column` is CPython's
  `(col / tabsize + 1) * tabsize` for a tab, and a form feed sets both to 0. `Leading.cont_line_col`
  and `indentation_level` give both columns the column at the first backslash whose column is not
  0. `MAXINDENT` is 100 entries, the zero at the bottom included, so 99 levels. `MAX_COLUMN` and
  `too_wide` are seedbed's guard against overflow (`IndentTooWide`), where CPython stops a line at
  `INT_MAX` columns with `E_COLUMNOVERFLOW`.
- Executable mirrors, declared. `leading_whitespace`, `indentation_level`, `indentation` and
  `dedent` transcribe the indentation loop of CPython's `tok_get_normal_mode`
  (`Parser/lexer/lexer.c`), the procedure the reference states in prose. The Rust's
  `scan_indentation`, `scan_step`, `advance`, `final_column`, `lex_indent` and `lex_dedents`
  follow the same loop, so these definitions go step for step with them and are not independent
  of them. The stack of columns is one list, top first, whose last entry is the zero the reference
  pushes before the first line, where the Rust has `indent`, `outer_indents` and `levels`; `dedent`
  pops with `takeWhile` and `dropWhile` the columns larger than the line's, the reference's "all
  numbers on the stack that are larger are popped off". `between_tokens` reads the gap one
  `whitespace` character or `line_joining` at a time, as `scan_blanks` does. `Tokens.lean`
  mirrors the main loop of `lexer.rs` function by function: `State` is `Lexer` (`pos`; `indents`
  for `indent`, `outer_indents` and `levels`; `stack` for `brackets`, `depth`, `contexts` and
  `context_levels`, as in Batch 12; `at_line_start`; `line_has_token`; `toks` for `tokens`),
  `State.emit` is `emit`, `step` is `lex_step` (`interpolated_text` when `text_mode` is `some`,
  else `code_step`), `code_step` is `lex_code`, `line_start` `lex_line_start`, `next_token`
  `lex_token`, `comment` `lex_comment`, `newline_token` `lex_newline`, `endmarker_token` `finish`,
  `run` the loop of `tokenize` with fuel `s.length`, `start` `start_state`, and `tokens`
  `tokenize` (`lexical_source_character`, then `encodings`, then `run`). `next_token` is the table
  at the top of the chapter: `starts_quoted` to `quoted`, `starts_name` (an ASCII letter, `_` or a
  byte at or above `0x80`) to `identifiers`, `starts_number` (a digit, or `.` and a digit) to
  `numbers`, `#` to `comment`, a line end to `newline_token`, anything else to `operators_in`. So
  `tokenize_correct` shows that `lexer.rs` runs the token rules of Batches 11 and 12 and the
  line rules above in this loop, not that the loop was found apart from the Rust. One definition
  follows the reference rather than the Rust: `dedents_at_end` counts the columns above zero where
  `finish` pops while the top is above zero; the two agree on every stack `indentation` builds.
  Possible future work: `between_tokens` and the extent of `leading_whitespace` could be restated
  as the longest match of `(whitespace | explicit_joining)*` plus two refusals, and the column as a
  fold of `next_column`, which would make more of line structure declarative.
- `TokenExamples.lean`: 41 checks by `decide +kernel`, which build in about 24 s: 37 of `tokens`
  on whole inputs of at most 20 bytes (indents and dedents, inconsistent tabs and dedents, a form
  feed, a joining in the leading whitespace, blank and comment lines, joinings, brackets across
  lines, an unclosed and an unmatched bracket, the end of the input without a line end, after a
  comment, a backslash or whitespace, the empty input, `\r\n` and a lone `\r`, a byte order mark,
  encoding declarations accepted and refused, a NUL, a byte that is not UTF-8, a name outside
  ASCII, two f-strings) and 4 single steps at the limits (99 and 100 entries on the stack with
  `indentation`, a column at `MAX_COLUMN` with `leading_whitespace`). All 37 were run through
  python3.14: 24 give `tokenize`'s tokens, two of which `compile`'s parser then refuses (an
  indented first line, and `x`, a joining before `\r\n`, `y`); 10 are refused by `tokenize` and
  `compile`; `(]` is refused here and by `compile`, at the same offset, while `tokenize` lets it
  through; 2 differ by design: `x\r\ny\rz` is three lines here and for `compile`, while `tokenize`
  reads lines at `\n` only and gives `\rz` as one `OP`, and `# coding: latin-1` is refused here
  (UTF-8 only). Offsets, 0-based, against `compile`'s: a backslash before anything but a line end
  is refused at the backslash (`x \ y` at 2), CPython at the byte after it (3); a backslash or a
  joining at the end of the input at the backslash (`x\` and `x\` with a line feed, 1), CPython
  after it (2); an unclosed bracket at the end of the input (`(1,` and a line feed, 4), `compile` at
  the bracket (0); `utf8` after a byte order mark at the name (13), CPython at line 1;
  indentation errors at the first token of the line, which is CPython's line; a byte that is not
  UTF-8 at `compile`'s offset; a NUL has no CPython position.
- Batch 13 proves `tokenize_correct (source : Slice U8)
  (hsize : 2 * source.length + 2 ≤ Usize.max) : tokenize source ⦃ r => specResult r =
  Spec.Lexical.tokens (specSrc source) ⦄` (Status, Proved), where `specResult` maps `Ok tokens`
  to `.ok (specToks tokens)` (`Proofs/Parser/Bridge.lean`) and `Err e` to the same constructor
  with the offset's value. It is injective (`specResult_injective`), so this is equality. The
  proof goes through a map from `Lexer` to `State` (`abs`, `lean/Proofs/Lexical/LineMap.lean`)
  that extends Batch 12's `stack`, with one step lemma for each function of the mirror list above.
  For a fallible step on `&mut Lexer`, Aeneas returns both the Rust result and the updated
  lexer. `afterLex` in `lean/Proofs/LexerResult.lean` presents the lexer on success and the
  original error on failure. The step lemmas compare that outcome to the specification.
- Evaluating the specification is quadratic per file: `Re.longest` derives through dead states
  to the end of the input, `characters` decodes the whole rest of the source, and `committed`
  runs `longest` twice more. One call of `identifiers` and `numbers` took about 52 ms with 1 KB
  after the token and 546 ms with 10 KB. `strings` has the same cost, and `middle_length` calls
  `longest` once per character of the text. So the whole-file examples stay small.

## Testing

- The oracle is CPython. Token streams are compared with `tokenize`, on the standard library and
  on real projects; trees with `ast.parse`, printed by the dumper in `tools/diff_ast.py`, on the
  fixtures.
- Each grammar rule has fixtures, each a complete Python file that makes the parser take one
  alternative of the rule: `crates/seedbed_python/resources/ast/<group>/<rule>__<n>.py`, at least
  one per alternative, and `crates/seedbed_python/resources/reject/<group>/<rule>__<n>.py` for
  input the rule must refuse. There are no expected files: CPython is the oracle at every run.
  Write the fixtures first, see `make ast ONLY=<group>/<rule>` fail, then write the rule. There
  are 1900 files under `resources/ast` (26 groups) and 868 under `resources/reject` (25 groups);
  `resources/tokens` holds 67 files and `resources/tokens_reject` 74.
- `make ast` builds `examples/tree.rs` and runs `tools/diff_ast.py`. The example prints the tree
  one node per line, indented two spaces a level, each line `label: value`: the root is labelled
  `root`, a field by its ASDL name, a list item by its index. A node is its ASDL kind, followed by
  `start..end` in bytes when its ASDL type has position attributes (`NodeKind::has_position`,
  generated from the ASDL); a sequence is `[len]` with its items below; a missing optional is
  `None`; an identifier or a `string` is its text; a `constant` is `int`, `float`, `complex`,
  `str`, `bytes`, `True`, `False`, `None` or `Ellipsis` and the range; an enumeration value is its
  name (`Load`, `Add`, `Eq`); an `int` its number. Fields come in ASDL order and every field is
  printed: `examples/tree/fields.rs` is generated by `tools/gen_tree.py` from the ASDL, and
  `tools/diff_ast.py` reads the same ASDL with `gen_tree.read_module`, so neither side can skip a
  field. A refused file prints `error <offset>` (lexer), `error too deep <offset>`,
  `error too large` or `error invalid syntax <offset>` and
  exits 1.
- `tools/diff_ast.py` prints the same lines from `ast.parse`, with a position as the start of its
  line (lines end at `\n`, `\r\n` or `\r`; line 1 starts after a byte order mark) plus the column,
  which CPython counts in UTF-8 bytes, and a constant's kind from the type of its value. It prints
  the first differing line of each fixture. Names are compared after NFKC: seedbed prints the
  source text of a name (`ﬁ`), CPython the normalised identifier (`fi`), so diff_ast.py normalises
  seedbed's lines with `unicodedata.normalize("NFKC", ...)` before comparing. CPython gives an
  identifier no position, so the example checks the ranges itself: every identifier of a node
  with a position lies inside that node's range, and an `Attribute`'s `attr` starts at or after
  the end of its `value`. A violation prints a `bad identifier range` line, which no CPython dump
  has. `diff_ast.py` exits 1 when `resources/ast` or `resources/reject` is missing, or when `ONLY`
  matches no fixture. For a file under
  `resources/reject`, `ast.parse` must raise `SyntaxError` (otherwise the fixture is wrong) and the
  example must exit 1. Any difference makes `make ast` exit 1.
- The example calls `parse_checked`, so the fixtures of the check pass go through `check` as well:
  `resources/reject/checks/<kind>__<n>.py` (146 files, kinds `strings_mixed`, `conversion`,
  `escape`, `int_digits`, `future`, `complex_part`) are refused by `ast.parse` and by seedbed, and
  `resources/ast/checks/<kind>__<n>.py` (160 files, the same kinds) are valid near-misses compared
  tree for tree. `make ast ONLY=checks` runs both. `check.rs` has unit tests, and the specification
  has its examples (Check pass).
- Known gaps that no fixture may cover yet: nesting beyond the parser budget, such as more than
  60 parentheses or 56 list displays at statement level, depending on position (`MAX_DEPTH`; CPython
  accepts 200); decoded string values and what only `compile` refuses (see Check
  pass).
- A test belongs in an existing file when one covers the behaviour.
- `make corpus-tokens` (not part of `make check`) runs `tools/corpus_tokens.py`, which compares
  seedbed's tokens with `tokenize`'s on every `.py` file under `sysconfig.get_path("stdlib")` of
  `python3.14`, `site-packages` excluded: 1870 files, about 5 s on an Apple silicon Mac with one
  seedbed process per file across all cores. It prints one line for every file that does not
  match. Each file falls in one class: 1863 match; 3 are refused by both
  (`test/tokenizedata/bad_coding.py`, `bad_coding2.py`, `badsyntax_pep3120.py`); 3 are refused by
  design because they are not UTF-8 or declare another encoding
  (`test/encoded_modules/module_iso_8859_1.py`, `module_koi8_r.py`,
  `test/tokenizedata/coding20731.py`); 1 is refused by design because `compile` refuses it
  (`test/tokenizedata/badsyntax_3131.py`, a `€` used as a name); 0 differ. A refusal belongs to a
  class only if seedbed refuses where CPython does:
  - refused by both: `tokenize` raises, and seedbed's error is on the line that `tokenize` or
    `compile` reports, or at the end of the file when `tokenize` reports an end-of-file error.
    When neither names a line (an unknown encoding, a null byte), the position is not compared.
    The three stdlib files are all of this last kind for `tokenize`; `compile` names line 1 for
    `bad_coding2.py` and `badsyntax_pep3120.py`, where seedbed refuses too.
  - not UTF-8: `tokenize` accepts, the file is not UTF-8 or declares an encoding other than
    UTF-8, and seedbed's error is at the first byte that is not UTF-8 or inside the encoding name
    of the declaration on line 1 or 2.
  - compile refuses: `tokenize` accepts, `compile` refuses on seedbed's error line, and the token
    `tokenize` starts at seedbed's error offset is not a Python token: a name that is not an
    identifier, an operator CPython does not define, or an error token. A parser error such as
    `x = ~` is not in this class.
  - Anything else is a difference, including a file seedbed accepts that `tokenize` refuses or
    that is not UTF-8.

- `make corpus-ast` (not part of `make check`) runs `tools/corpus_ast.py`, which compares seedbed's
  tree (through `parse_checked`) with `ast.parse` on every `.py` file under the standard library of
  `python3.14`, `site-packages` excluded, and puts each file in one class: match, refused by both,
  refused by design (not UTF-8) or different. It prints one line for each file that does not match
  and a summary. On the 1870 files of python3.14's standard library 1863 give the same tree as
  `ast.parse`, 4 are refused by CPython too, 3 are refused by design because they are not UTF-8,
  and 0 differ (about 9 s).
- `make bench` (not part of `make check`) builds `examples/bench.rs` in release and runs
  `tools/bench.py`, which times `tokenize`, `parse` and `check` over the standard library files of
  `python3.14` that seedbed accepts and times `ast.parse` on the same files for comparison.

## Release builds

`make release` runs `tools/pgo/build.py` with the pinned Rust toolchain. It builds for the
host triple at the default CPU baseline. The workspace libraries and the `seedbed` binary go directly under `target/pgo/<host>/release/`,
and the example binaries (`bench`, `tokens`, `tree`, `corpus`) under its `examples/`.
Plain `cargo build --release` retains its ordinary profile. No global compiler flags change.

The driver installs the matching `llvm-tools-preview` component through rustup if needed.
It builds an instrumented `bench` in a fresh temporary directory and runs it with zero
timed repetitions. The input is the sorted list of top-level `tools/*.py` files.
The benchmark runs `tokenize` and `parse_checked` to select inputs, then counts tokens.
Every file must be accepted. The standard library and local application corpus are held
out for evaluation. Training reads Python source as bytes and never executes it.

The toolchain's `llvm-profdata` merges just that run's counters. A unique absolute profile
path makes Cargo rebuild with the new profile. The driver checks that the optimized build
accepts the same files and reports identical totals. `python3.14 tools/pgo/build.py --test`
also runs the Rust test suite with that profile. Temporary profiles are removed on exit.
The compiler flags apply only to the release subprocesses. Translation and Lean verification
continue to use the same Rust sources and proof obligations.

The Rust guardrails workflow checks formatting, Clippy, structural rules, tests,
Python fixtures and the rule inventory on pull requests and pushes to main. Pull requests also
compare profile-guided builds of the base and proposed merge on one Linux
runner. The full translation and proof checks run in the commit hook and the
release workflow.

The release workflow runs on a manual dispatch or a `v*` tag. It gates native builds on
`make check`, then trains, builds and tests separately on macOS ARM64, Linux x86-64,
Linux ARM64 and Windows x86-64. The workflow retains a tar archive per host in Actions.

## Speed

Save the reference executable after `make release` before rebuilding in the same checkout.

```sh
cp "target/pgo/$(rustc --print host-tuple)/release/examples/bench" target/reference-bench
make bench-compare BASELINE=target/reference-bench
```

This rebuilds the candidate with PGO. It times both orders over the Python standard
library with seven repetitions per block. Acceptance, byte and token totals must agree.
Review the median for each stage. For different executables, the command fails if
all 14 candidate end-to-end times exceed the slowest reference time. Identical
executables still undergo the workload and heap checks. Overlapping times alone
cannot establish equal speed.
Rerun on a quiet machine and review any consistent slowdown before merging.

On Linux with Valgrind, add `DHAT=1` to the comparison. The profiler measures
`ast.py`, `tokenize.py`, `collections/__init__.py` and `json/decoder.py` from the
same interpreter in both builds. Subtracting zero repetitions from one removes
startup and input selection. The remaining work includes all four benchmark stages,
their setup, timing and output. More allocated bytes or blocks fail the comparison.
Instruction counts are reported for review. The ordinary Rust tests also bound
type sizes and retained buffer capacity and exercise source ranges and checked
parsing under byte mutations and truncation.

`make bench` runs `make release` and passes its `bench` executable to `tools/bench.py`.
`make bench-baseline` runs the same script on a plain release build. Both are separate
from `make check`. The example reads every file of the `python3.14` standard library (without
`site-packages`, the list `make corpus-ast` uses) that seedbed accepts, and times each stage over all
files in one thread, best of 7 runs: `tokenize`, `parse` (given the tokens, tree dropped inside the
timer), `check` (given the tree) and `tokenize` plus `parse_checked` end to end. File reading is outside
the timers. The script then times `ast.parse` on the same bytes, best of 7 runs, in one process. The
example prints integer nanoseconds only, since float arithmetic is forbidden in the workspace lints.

Baseline at `65b6bf6f`, measured on 2026-12-16, Apple M1 Max (10 cores), macOS 27.0.1, release profile (`lto = "fat"`,
`codegen-units = 1`), rustc 1.96.0, python 3.14.7, on a machine shared with other work (load average at the start of the runs 7 to 9 on 10 cores, from other
work; the 5 and 15 minute averages, 22 and 44, were inflated by my own translation and Lean build just before). 1863 files of 1870 (the 7 others are refused by
both or by design), 36.54 MB, 6.41 million tokens (every token kind counted, comments and newlines included).
Two runs in a row gave the figures below within 1 percent for the seedbed stages and 5 percent for Python:

| stage | ms | MB/s | million tokens/s |
| --- | --- | --- | --- |
| `tokenize` | 215 | 170 | 29.9 |
| `parse` | 1201 | 30.4 | 5.3 |
| `check` | 76 | 480 | 84 |
| `tokenize` + `parse_checked` | 1494 | 24.5 | 4.3 |
| `ast.parse` (CPython 3.14.7) | 3800 to 4100 | 9.0 to 9.6 | not measured |

In this baseline, the full pipeline was 2.6 to 2.7 times faster than `ast.parse` on the same files.
The check pass cost about 6 percent of `parse`, and `parse` took 80 percent of the time.
`ast.parse` builds Python `ast` objects for the whole tree, while seedbed builds its arena `Tree`.

On 2026-12-16 a separate comparison timed `tokenize` plus `parse_checked` before and after reserving
the memo table, updating its entries in place and skipping the temporary vectors for missing
separators. The same 1863 files were held in memory. Both versions ran in one single-threaded release
binary with Ruff 0.17.7's parser, targeting Python 3.14. The comparison used rustc
`nightly-2026-11-25` for all three, fat LTO, one codegen unit and the system allocator. Each
parser built and dropped its own tokens and tree. The 12 timed rounds followed one warm-up and
used each of the six orders twice. The median elapsed times were 1807 ms at `65b6bf6f`, 1163 ms
after the changes and 285 ms for Ruff. The corresponding median CPU times were 1721, 1149 and
283 ms. Compare these medians within this run. The `make bench` table above uses best times and a
different compiler.

The compact memo table halved the row size from 400 to 200 bytes. A second comparison on the same
machine and corpus used the same compiler and settings, with all 24 orders of four parsers after
one warm-up. Median elapsed times were 1676 ms at `65b6bf6f`, 1144 ms after the first optimization,
1078 ms with compact slots and 280 ms for Ruff. Corresponding median CPU times were 1651, 1126,
1068 and 278 ms. The compact parser beat the previous version in 20 of 24 rounds by elapsed time.
On `test/test_typing.py`, the file with the most significant tokens (86,872), median peak process
RSS across six fresh processes per build fell from 51.73 MiB to 35.84 MiB.

In the same four-way benchmark after the left recursion change, elapsed medians were 1776 ms
at `65b6bf6f`, 1155 ms with compact slots, 937 ms with the growth shortcuts and 304 ms for the
parser shared by Ruff and ty. CPU medians were 1697, 1115, 901 and 291 ms. The shortcuts reduced
median CPU time by 19.2 percent and used less CPU in 24 of 24 rounds. A separate count on
the compact build found that 8,343,108 of 8,377,992 follow-up rounds across the six binary
rules had no matching operator. These measurements exclude lint and type checking.

The primary expression shortcut removed 1,152,841 unused nodes across the same 1863 files,
reducing the total from 6,886,055 to 5,733,214. The tree output was byte-for-byte identical.
On Rust 1.96.0 with tokens preloaded, median time for `parse` went from 585.3 to 540.3 ms.
For `tokenize` plus `parse_checked` the medians went from 847.4 to 829.2 ms. Each
comparison alternated the two versions for 12 timed rounds after warm-up.

A fresh four-way run on `nightly-2026-11-25` used the same settings and 24 orders as before.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 1671.8 ms | 1648.3 ms |
| Before the primary shortcut | 871.9 ms | 859.7 ms |
| With the primary shortcut | 817.4 ms | 809.5 ms |
| Ruff and ty shared parser | 281.3 ms | 277.8 ms |

Keeping the first operand in `bool_op` and `power_operator` removed the need to memoise
`conjunction`, `inversion` and `await_primary`. The previous parser also wrote 1,752,503
`factor` entries without reading any of them back on these files. Dropping all four slots
reduced each memo row from 200 to 168 bytes. A separate instrumented pass counted 43,181,919
lookups and 37,066,282 writes before the change, 31,249,246 lookups and 30,213,850 writes after it.
Each retained rule had the same counts in both versions.

The four-way comparison used the same 1863 files, one thread and all 24 orders on
`nightly-2026-11-25` again. Seedbed ran `tokenize` plus `parse_checked`. The comparison
excludes file I/O, linting and type checking.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 1604.5 ms | 1594.5 ms |
| With the primary shortcut | 802.4 ms | 798.9 ms |
| With the smaller memo table | 734.4 ms | 732.0 ms |
| Ruff and ty shared parser | 273.6 ms | 272.7 ms |

The new parser used less CPU in 24 of 24 paired rounds. On Rust 1.96.0 with tokens
preloaded, median elapsed time for `parse` went from 473.8 to 416.7 ms over 12 timed
rounds. Both versions allocated 5,733,214 arena nodes and printed identical trees. On
`test/test_typing.py`, median peak process RSS went from 32.39 to 29.71 MiB across
six fresh processes per version.

The tokenizer now updates the lexer in place and checks ASCII in blocks of 32 bytes.
On Rust 1.96.0, median elapsed time for `tokenize` went from 243.3 to 123.8 ms,
with the new version faster in 12 of 12 alternating rounds. The same compiler
gave medians of 831.3 and 681.5 ms for `tokenize` plus `parse_checked`. A separate
comparison of the standard library and token fixtures found identical token kinds and
byte ranges for 6,416,553 tokens and identical error kinds and offsets for 81
rejections across 2,011 inputs.

The four-way comparison used the same 1863 accepted files on `nightly-2026-11-25` and
the same single-threaded release settings. Seedbed ran `tokenize` plus `parse_checked`.
The new tokenizer reduced elapsed time for the whole pipeline in 23 of 24 paired
rounds. The measurements exclude file I/O, linting and type checking.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 1696.4 ms | 1657.3 ms |
| With the smaller memo table | 774.9 ms | 759.1 ms |
| With the tokenizer changes | 657.0 ms | 645.9 ms |
| Ruff and ty shared parser | 286.7 ms | 278.2 ms |

The parser now folds binary chains directly, caches 16 rules per token, and reuses the
first operand of comparisons and conditional expressions. The checker scans tokens
once on the common path. On Rust 1.96.0, median elapsed time for `parse` with preloaded
tokens went from 448.4 to 341.1 ms across 1863 accepted files, with the
new version faster in 12 of 12 alternating rounds. The same compiler gave
medians of 678.7 and 512.2 ms for `tokenize` plus `parse_checked`. The two versions
agreed on all 5,733,214 arena entries by count, with equal counts on each file.

The single-threaded release comparison on `nightly-2026-11-25` used the same files,
build options and 24 orders. The new parser and checker reduced elapsed time for
the whole pipeline in 24 of 24 rounds.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 1909.3 ms | 1792.0 ms |
| With the faster tokenizer | 741.7 ms | 703.2 ms |
| With the parser and checker changes | 552.8 ms | 514.1 ms |
| Ruff and ty shared parser | 310.6 ms | 297.7 ms |

The machine was shared during these measurements. Compare versions within each
table because load varied between runs. In the table above, Seedbed used 1.73 times the
CPU time of the shared parser, down from 2.36 times with the tokenizer changes alone.
Median peak resident memory for the full corpus fell from 195.16 to 117.99 MiB.
This includes the preloaded source files and uses six fresh processes per version.

On 2026-12-17 the statement and single-atom shortcuts and inlined dispatch
reduced median elapsed time for `parse` with preloaded tokens from 358.3 to
298.0 ms on Rust 1.96.0. The new parser was faster in 12 of 12 alternating
rounds. The same compiler gave medians of 519.3 and 444.8 ms for `tokenize` plus
`parse_checked`. Both parsers built 5,733,214 arena nodes, with equal counts per file.

The single-threaded release comparison on `nightly-2026-11-25` again used all
24 orders on the same 1863 files. Seedbed used less CPU than `de672455` in
24 of 24 rounds. The median fell by 9.9%, from 1.74 to 1.57 times
the CPU time of the shared parser. These measurements cover the in-memory
pipeline and exclude file I/O, linting and type checking.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 1687.0 ms | 1667.3 ms |
| Seedbed at `de672455` | 497.8 ms | 490.5 ms |
| With faster parser dispatch | 451.3 ms | 442.0 ms |
| Ruff and ty shared parser | 288.5 ms | 282.0 ms |

A second comparison on 2026-12-17 measured the primary expression shortcut,
the bounded assignment scan, smaller memo rows and the new arena reservation.
The parser built 4,715,813 nodes instead of 5,733,214, a reduction of
17.7% from avoiding temporary targets. The two versions printed identical
trees from the root and gave the same errors across 2011 files. Memo rows
shrank from 128 to 112 bytes. Across 5,995,805 significant tokens this saves
95.9 MB of initialization per pass. The median peak RSS for the full corpus
went from 118.19 to 98.49 MiB in six pairs of fresh processes.

On Rust 1.96.0 median process CPU time for `parse` with preloaded tokens went
from 297.1 to 230.3 ms (22.5% less), with lower CPU time in 12 of 12
alternating rounds. The machine was under load and elapsed times varied
considerably. A separate set of 12 rounds gave median elapsed times of 562.7
and 430.2 ms for `parse` alone.

The single-threaded `nightly-2026-11-25` comparison used the same 1863 accepted
files and all 24 orders. Seedbed used less CPU than `def2108f` in 24 of 24 rounds.
Median CPU time fell by 13.5%, from 1.56 to 1.35 times the shared parser's
CPU time. These measurements exclude file I/O, linting and type checking.

| Version | Median elapsed | Median CPU |
| --- | ---: | ---: |
| Seedbed at `65b6bf6f` | 2170.9 ms | 1698.5 ms |
| Seedbed at `def2108f` | 517.3 ms | 443.3 ms |
| With faster expressions and smaller memo rows | 452.7 ms | 383.3 ms |
| Ruff and ty shared parser | 333.9 ms | 283.4 ms |

On 2026-12-17 two comparisons on the same 1,863 files measured the statement,
call and string shortcuts against `ef5fc24c`. Both runs used the same single-threaded
release binary on `nightly-2026-11-25` and all 24 execution orders after warm-up.
The table reports medians. Machine load varied substantially, especially during the
repeat run. Compare CPU times within each run. Seedbed used less CPU in 23 of 24
rounds in the first run and 23 of 24 in the repeat. These measurements exclude
file I/O, linting and type checking.

| Version | First CPU | First elapsed | Repeat CPU | Repeat elapsed |
| --- | ---: | ---: | ---: | ---: |
| Seedbed at `ef5fc24c` | 405.8 ms | 514.3 ms | 415.6 ms | 2137.6 ms |
| With fewer temporary vectors and faster calls | 374.5 ms | 513.5 ms | 390.6 ms | 1994.8 ms |
| Ruff and ty shared parser | 300.2 ms | 417.8 ms | 308.3 ms | 1436.8 ms |

With tokens preloaded, median CPU time for `parse` alone on Rust 1.96.0 went
from 229.2 to 203.0 ms and from 305.7 to 280.4 ms over 12 alternating rounds per run.
An independent count of temporary vectors at three sites fell from 1,467,354
to 624,372. Calls to `singleton_seq` fell from 1,106,009 to 568,564, string-part
lists from 266,594 to 7,484 and keyword or starred lists from 94,751 to 48,324.
These counts exclude growth of existing buffers and all other allocation sites.
The arena held 4,642,458 nodes across the corpus, down from 4,715,813. The
reachable trees and errors agreed on all 2,011 comparison inputs.

On 2026-12-18, the pinned Rust 1.96.0 release benchmark on Apple Silicon took 330.2 ms
for `tokenize` plus `parse_checked` with `make bench-baseline` and 271.3 ms with
`make bench` (17.8% less elapsed time, best of seven). Both accepted 1,863 files.

A separate paired comparison built Seedbed and the parser shared by Ruff and ty
(`ruff_python_parser` at `68ee7e86ace3`) together with `nightly-2026-11-25`, fat LTO and
one codegen unit. Both parsers trained on the same 11 Python tools, 83,955 bytes, in
both orders. No file contents overlapped between training and either evaluation set.
In each of ten blocks, build order alternated. Each process warmed up both parsers
and timed two passes per parser in opposite orders. The table gives median process CPU
time over 20 samples per build. Timings include dropping output and exclude I/O,
linting and type inference. Seedbed used less CPU with PGO in every pair on both sets.

| Corpus | Seedbed ordinary | Seedbed PGO | Ruff/ty ordinary | Ruff/ty PGO | Gap with PGO |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 348.07 ms | 276.75 ms | 280.85 ms | 255.74 ms | 8.2% |
| Local projects, 1,518 files | 122.55 ms | 99.54 ms | 99.92 ms | 90.08 ms | 10.5% |

The 2026-12-18 lexer comparison put `3292ddbb`, the optimized lexer and the same Ruff/ty
parser in one binary with the same PGO training set. Each of the six parser orders ran six
times per corpus after warmup. These are median CPU times from the lower-load repeat on the
shared M1 Max. Each gap uses the median time of the shared Ruff/ty parser as its denominator.

| Corpus | Before | Optimized | Ruff/ty | Gap before | Gap after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 274.33 ms | 271.26 ms | 254.31 ms | 7.9% | 6.7% |
| Local projects, 1,518 files | 99.25 ms | 96.97 ms | 89.41 ms | 11.0% | 8.5% |

Across both runs, the median reduction within each pair was 0.8% and 2.0% respectively
over 72 rounds per corpus. On pinned Rust 1.96.0, tokenization alone used 3.9% and 5.5%
less CPU by the same paired measure over 40 rounds per corpus.

The 2026-12-18 comparison of first-byte dispatch, ASCII lookup and compact memoization
used `43fdc88c` as the baseline and the same Ruff/ty revision, corpora and PGO setup.
The table gives median process CPU times across two runs, 72 rounds per corpus.
Each of the six parser orders ran 12 times after warmup. A negative gap means Seedbed
used less CPU than the shared parser. Differences below 1% are too small to call a lead.

| Corpus | Before | Optimized | Ruff/ty | Gap before | Gap after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 269.316 ms | 252.108 ms | 253.075 ms | 6.42% | −0.38% |
| Local projects, 1,518 files | 97.151 ms | 91.265 ms | 89.609 ms | 8.42% | 1.85% |

Median paired CPU savings were 6.36% and 6.26% respectively. In a separate comparison
on pinned Rust 1.96.0, the median paired savings over 40 rounds were 4.66% and 5.04%
for the full pipeline and 7.89% and 9.34% for tokenization alone. Instrumentation counted
1,182,594 extra rows for 5,995,805 significant tokens and 440,606 for 2,066,780.
Initialized memo storage averaged 38.93 and 40.47 bytes per position, down from 112.
These counts exclude unused capacity and allocator overhead.

On 2026-12-18, `2a8e5653` shared parameter prefixes, stopped statement lists at dedent
and EOF, reused cached single arguments, wrote single comparisons directly into the
tree and parsed the first starred expression once. The same PGO harness timed it
alongside `f7ebfa92` and the shared Ruff/ty parser at `68ee7e86ace3` on an M1 Max.
Each of the six orders ran 12 times per corpus after warmup. The table shows median
process CPU times over 72 rounds. Savings use the Ruff/ty median as the denominator.

| Corpus | Seedbed before | Seedbed after | Ruff/ty | CPU saved vs Ruff/ty | Rounds ahead of Ruff/ty |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 259.415 ms | 239.335 ms | 261.620 ms | 8.52% | 71/72 |
| Local projects, 1,518 files | 93.898 ms | 86.350 ms | 92.983 ms | 7.13% | 68/72 |

Both runs favored Seedbed on both corpora. Compared with `f7ebfa92`, median CPU time
fell by 7.74% and 8.04%. A separate Rust 1.96.0 build showed median paired savings
of 7.51% and 7.55% over 40 rounds. Timings include tokenization, parsing, syntax
checks and dropping the results. They exclude I/O, linting and type inference.

On 2026-12-19, `afcb457d` extended assignment lookahead, skipped digit scans for short
number tokens, reused expression cache entries, bypassed the string cache for single
literals, shared the first simple statement and tracked patterns during parsing.
The same M1 Max PGO harness compared it with `45cfe26e` and the shared Ruff/ty parser
at `68ee7e86ace3`. All three ran in the same binary on the same preloaded files.
The table gives median process CPU time across 72 rounds per corpus after warmup,
with each of the six orders run 12 times. Each percentage uses the indicated
reference median as its denominator.

| Corpus | Seedbed before | Seedbed after | Ruff/ty | CPU saved vs before | CPU saved vs Ruff/ty |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 225.621 ms | 216.385 ms | 243.197 ms | 4.09% | 11.02% |
| Local projects, 1,518 files | 81.049 ms | 78.079 ms | 85.221 ms | 3.67% | 8.38% |

Seedbed used less CPU than Ruff/ty in all 72 rounds on each corpus. It beat the
previous revision in 72 and 70 rounds respectively. A separate 40-round Rust 1.96.0
PGO comparison with the previous revision showed median CPU reductions of 3.92%
and 3.68%. The 11 training files shared no content hashes with either corpus.
The measurements cover tokenization, checked parsing and dropping results.
They exclude file I/O, linting and type inference.

Later on 2026-12-19, `e645937d` added zero-initialized memo rows, four-space
indentation steps, 16-byte scans in triple-quoted strings, a narrower scan for
chained assignments and shortcuts for bare targets and keyword arguments.
The same M1 Max PGO harness timed `825b760b`, the optimized parser and the shared
Ruff/ty parser at `68ee7e86ace3` in one binary. The table shows median process
CPU time per pass over preloaded files. Each of the six orders ran 12 times
after warmup. Savings use each reference median as the denominator.

| Corpus | Seedbed before | Seedbed after | Ruff/ty | CPU saved vs before | CPU saved vs Ruff/ty |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard library, 1,863 files | 213.524 ms | 208.435 ms | 240.680 ms | 2.38% | 13.40% |
| Local projects, 1,518 files | 76.539 ms | 75.032 ms | 83.593 ms | 1.97% | 10.24% |

Seedbed used less CPU than Ruff/ty in 72 of 72 rounds on each corpus and less
than `825b760b` in 69 and 70 rounds respectively. On pinned Rust 1.96.0,
40 alternating PGO rounds showed median CPU reductions of 2.67% and 2.38%
versus `825b760b`. The 11 training files and both evaluation corpora were
disjoint by content hash. Timings include tokenization, checked parsing and
dropping the results. They exclude I/O, linting and type inference.

## Status

The plan `plans/2026-12-11-full-python-grammar.md` is complete. The state:

- All 199 rules of CPython 3.14's `python.gram` (the ones reachable from `file`, without the `invalid_*`
  rules) have a Rust function and a proved `parse_<rule>_spec` (199 names in `theorems.txt`, which has 263
  names in all). `pending_functions.txt` and `pending_proofs.txt` are empty. The specification is the single
  grammar `Spec.pythonGrammar`.
- Whole-file theorems: `tokenize_correct`, `parse_file_correct`, `tokenize_then_parse_correct`,
  `parse_file_no_too_deep`, and for the check pass `check_correct`, `parse_checked_correct` and
  `tokenize_then_parse_checked_correct`. `grammar_fuel_enough` says the specification's fuel is never what
  decides a result. No theorem was weakened to finish the plan; the hypotheses are listed under Proof template.
- Tested against CPython: `make tokens` and `make ast` on the fixtures, `make corpus-tokens` and
  `make corpus-ast` on the 1870 files of python3.14's standard library. `make corpus-ast` through
  `parse_checked`: 1863 files give the same tree as `ast.parse`, 4 are refused by both, 3 are refused by
  design (not UTF-8), 0 differ. `make ast`: 1900 fixtures match `ast.parse` and 868 reject fixtures are
  refused by both.
- Speed, build cost and sizes: see Speed and Proof cost.

What is proved, in plain words:

- The tokenizer never panics, its tokens cover the source with only blank gaps between them (so the
  source can be rebuilt), and its result, errors and offsets included, is exactly what the Lean
  specification of the lexical rules computes (`tokenize_correct`). Parts of that specification (the
  main loop, the indentation procedure and the f-string steps) are declared mirrors of the Rust, so for
  them the theorem certifies a change of representation, not agreement with an independent description.
- The parser never panics, and for every rule and every input its answer (match and where it ends, no
  match, hard error, or too deep) agrees with the specification, a PEG semantics of `python.gram` with
  CPython's tree actions. For a whole file (`parse_file_correct`) the tree it returns means the tree the
  specification builds, or the specification refuses.
- The check pass refuses exactly what the specification's six checks refuse, and `parse_checked` agrees
  with the grammar specification followed by those checks.

What is only tested, not proved:

- That the lexical specification agrees with CPython's tokenizer, that the grammar specification
  (the generated grammar and the hand-written actions) agrees with CPython's parser, and that the six
  checks of `lean/Spec/Checks.lean` are CPython's action refusals. The oracle is
  python3.14: the fixtures, the standard library corpus and differential runs of generated programs.
- The offsets in errors (they are the start of the first unparsed statement or token, not CPython's), and
  error messages (there are none).

Where seedbed differs from CPython (details in the Tokens, Check pass and Known differences sections):

- Nesting. `MAX_DEPTH` is 1200, which accepts 60 nested parentheses (CPython 3.14: 200), 53 nested
  comparisons, 70 nested calls, and a multiline `elif` chain of at most 1171 links. The limit comes from the
  stack, measured on a 2 MiB thread in a debug build, not from the proofs. GitHub issue 4 on the
  repository tracks raising it; the preferred option there is a depth budget that the caller passes to
  `parse`.
- Refused here by design: source that is not UTF-8 and every encoding declaration but UTF-8, a lone `!`
  outside a replacement field, `<>` (so `barry_as_FLUFL` is not supported), U+FEFF anywhere but as a
  leading byte order mark, a bytes literal holding a byte at or above `0x80` (`b'é'`, which CPython refuses
  only in `compile`), and a token list of more than 1431655765 significant tokens (`TooLarge`). The
  encoding declaration is read on lines that end at `\n` only, as `tokenize.detect_encoding` does, where
  the interpreter also ends a line at a lone `\r`.
- Accepted by both, refused only by `compile`: duplicate parameter names, `case [*a, *b]`, duplicate
  mapping keys and the other symbol-table errors.
- A few inputs that `tokenize` lets through and only `compile` refuses are refused by the tokenizer here
  (an unmatched closing bracket, a closing bracket that ends an f-string field, the closing quote inside a
  format specification).

Gaps in what `Means` and the statements check are listed under Known gaps in Proof template: no identifier
or `Constant.kind` text, no `type_comment`, the offset of `InvalidSyntax`, an excused `TooDeep` at fuel
`MAX_DEPTH / 2`, `TooLarge` left unconstrained in `FileAgrees`, and the size hypotheses (`Room`).

`attic/` holds an earlier throwaway spike built on ruff and oxc. Do not build on it.

Per-batch notes of how the work landed are under History of the batches at the end of this file.

Pinned toolchain for verification:

- Aeneas release `nightly-2026.12.11-0a8562f` (`AENEAS_TAG` in the `Makefile`), which bundles
  Charon `0.1.338` (`3f69bd9`) and the Aeneas Lean library. `make tools` installs a release asset
  only if its SHA-256 matches the line for `AENEAS_TAG` in `tools/aeneas.sha256`; bumping
  `AENEAS_TAG` means adding the new hashes there.
- `make translate` passes `-max-heartbeats 2000000` to Aeneas, so the generated `Funs.lean` and `Types.lean` say
  `set_option maxHeartbeats 2000000` (Aeneas's default of 1000000 was reached by the mutual block at Batch 42: the
  `partial_fixpoint` elaboration of the whole block counts as one declaration, and 9 more members made it time out
  at its first definition). Raise it again in the `Makefile`, never in the generated file, when the block grows.
- Batch 69 raised it again: `-max-heartbeats 3000000` (the first `mutual` block is 322 members). `SeedbedPython.Funs` alone builds in about 219 s.
- Charon builds the crate with Rust `nightly-2026-11-25`, installed by rustup on first use.
- Lean `v4.36.0` through elan (`lean/lean-toolchain`), Mathlib `v4.36.0`.

The crate translates with no external functions and no `axiom`. Changes the toolchain forced on
the Rust:

- No variable may share a name with a module. Aeneas names definitions after their module path
  (`lexer.Lexer`, `lexer.push`), and Lean reads `lexer.push` as a field of a variable called
  `lexer`, so `Funs.lean` failed to compile. The `Lexer` value in `lexer.rs` is called `state`.
- `is_digit` uses `matches!(byte, b'0'..=b'9')` instead of `u8::is_ascii_digit`, which has no
  Lean model, with `#[expect(clippy::manual_is_ascii_check)]`.
- The indentation stack, in `lexer/indentation.rs`, no longer uses `Vec::pop`, which has no Lean
  model. It holds `Column` values, a column where a tab moves to the next multiple of 8 and one
  where a tab counts as 1. `Lexer.levels` counts the live entries of `outer_indents`:
  `save_indent` overwrites or pushes at `levels`, `restore_indent` reads
  `outer_indents[levels - 1]` and decreases `levels`. `levels` is the termination measure of the
  loop in `lex_dedents`: each iteration decreases it, or finds it at 0 and sets `indent` to the
  zero column, which ends the loop.

When a rule above is confirmed or corrected against the toolchain, update `tools/check_core.py`
and this file together.

Proved, in `lean/Proofs` against `lean/Spec` (no `sorry`, no new axiom; `#print axioms` on
`tokenize_total`, `tokenize_well_formed`, `tokenize_correct`, `parse_total`, `parse_file_total`,
`tokenize_then_parse`, `parse_pass_stmt_spec`, `grammar_fuel_enough`, `parseRule_fuel_stable`,
the step lemmas, the 199 `parse_<rule>_spec`,
`parse_file_correct`, `tokenize_then_parse_correct` and `parse_file_no_too_deep` lists only
`propext`, `Classical.choice` and `Quot.sound`):

- `tokenize_total`: for every source of `n` bytes with `2 * n + 2 ≤ Usize.max`, `tokenize`
  returns `Ok` or `Err`. It never panics: no integer overflow, no index out of bounds, no failed
  `Vec::push`, and every loop terminates. The size hypothesis is the only one: `Vec::push` fails
  when the vector is full, and the proof bounds the token count by `2 * n + 1`.
- `tokenize_well_formed`: under the same hypothesis, when `tokenize` returns `Ok tokens`, then
  `WellFormed source tokens` (`lean/Proofs/Spec.lean`): every token has
  `start ≤ end ≤ source.len()`; each token ends at or before the start of the next; the last
  token is `EndOfFile` with range `source.len()..source.len()`; and every byte before the first
  token or between two neighbouring tokens is a `GapByte` of that gap: a space, a tab, a form
  feed, or a byte of a backslash continuation (`\` followed by `\n`, `\r\n`, or a `\r` not
  followed by `\n`) that lies wholly inside the gap. So every byte of the source is inside
  exactly one token or is blank space in a gap, and the source can be rebuilt from the tokens.
  `tokenize_count` adds that there are at most `2 * n + 2` tokens.
- `lean/Proofs/Cursor.lean`: the byte scanners stay inside the source, and what `scan_blanks`
  skips is `Blank`: every byte is a `GapByte` of the skipped range. `continuation_end` returns
  the end of one backslash continuation, at least two bytes long and inside the source.
- `lean/Proofs/Indentation.lean`: the leading whitespace scanner never panics (`advance` checks
  both columns before adding at most 8), what it skips and the part before the last continuation
  are `Blank`, and a scan that consumed nothing has column 0, so an `Indent` always follows at
  least one byte and the token count bound holds.
- `lean/Proofs/Keywords.lean`: the keyword lookup never panics on a name inside the source.
- `lean/Proofs/Name.lean`: the UTF-8 decoder never panics and a sequence it accepts is at
  least one byte long and ends inside the source; the binary search stays inside its table and terminates with
  `high - low` as the measure; a name it accepts ends after its first byte and inside the source.
  What the tables hold and what the search returns is in `lean/Proofs/Lexical/` (part 2 below).
- `lean/Proofs/String.lean`: the string scanner never panics, a string it accepts ends after its
  first byte and inside the source, and `scan_prefix` stops inside the source.
- `lean/Proofs/Number.lean`: the number scanner never panics, and a number it accepts ends after
  its first byte and inside the source.
- `lean/Proofs/Operator.lean`: an operator is 1 to 3 bytes, and a byte it reads past the first is
  not the `0` that `byte_at` returns past the end, so the operator ends inside the source.
- `lean/Proofs/Lexical/` (Batch 11, part 1), against `lean/Spec/Lexical/`: `Bridge.lean` maps
  results to the specification (`specErr`, `specEnd`, `specResult`, each injective). `Re.lean`:
  `longest_eq_some` (`r.longest w = some n` exactly when `r` accepts `w.take n` and no longer
  prefix of `w`), `longest_eq_none`, `longest_congr`, `longest_alt`, `longest_star_char`,
  `longest_seq_char_cons`, and the language of `accepts` on `seq`, `alt`, `star`, `char`,
  `seqs`, `alts`, `opt`, `plus` and `lit`. `SourceCharacter.lean`: `decode_eq_some`
  (`decode w = some (c, n)` exactly when `c` is a scalar value whose `utf8` is a prefix of `w`
  and `n` its length), `decode_eq_none`, and `characters_of_decode`, the unfolding of
  `characters`. `Keywords.lean`: `keyword_spec_eq`, `keywords::keyword` returns
  `name_kind` of the name's bytes, and `NAME_longest_cons`. `Operators.lean`: `operator_eq`,
  `operator` returns the kind and width of `longest_symbol OP_outside_fields` on its three bytes
  for every first byte other than `()[]{}:!`; `longest_symbol_window` and `operators_window`, the
  longest symbol depends only on three bytes padded with `0`; and the answers for the brackets,
  `:` and `!` that `lex_operator` handles itself. `operator_eq` excludes `()[]{}:!`; those bytes,
  `lex_colon`, `lex_exclamation` and the brackets are proved against `operators_in` in
  `lean/Spec/Lexical/FStrings.lean` by `lex_operator_stack` (Batch 12, part (c2) below).
- `lean/Proofs/Lexical/` (Batch 11, part 2, names), against `lean/Spec/Lexical/Names.lean` and
  `SourceCharacter.lean`; `#print axioms` on the four theorems below lists only `propext`,
  `Classical.choice` and `Quot.sound`. `Decode.lean`: `decode_spec_eq`, for a position inside the
  source whose byte is at least `0x80`, `name::decode` returns, with its values as `Nat`, exactly
  `Spec.Lexical.decode` of the rest of the source, `none` included; `decode_some_bytes` gives the
  bytes of every character `decode` accepts. `Xid.lean`: each of the 15 table constants lies
  between the two thresholds of the `if` chain that chooses it and is sorted with a gap between
  neighbouring ranges, and every `XID_Start` range lies inside one `XID_Continue` range, all three
  by `decide +kernel`; from them `in_ranges_eq` (the binary search returns whether some range of a
  sorted table holds the code point), `xid_start_eq` and `xid_continue_eq` (the chosen chunk holds
  the code point exactly when `Spec.Lexical.xid_start`, resp. `xid_continue`, does) and
  `xid_continue_of_start`. `Names.lean`: `start_width_eq` and `continue_width_eq`, for a position
  inside the source the width is `n` when the first entry of `characters` of the rest of the
  source is `(c, n)` with `name_start c` (resp. `name_continue c`), and 0 otherwise or when
  there is none; `scan_name_loop_eq`, the scan ends after the widths of the leading characters
  that are `name_continue`, for every position; and `lex_name_eq`, for a start inside the
  source, `specEnd (lex_name source start) = (identifiers (specSrc source) start).map Tok.stop`,
  the `UnexpectedByte` error included.
- `lean/Proofs/Lexical/` (Batch 11, part 3, numbers), against `lean/Spec/Lexical/Numbers.lean`;
  `#print axioms lex_number_eq` lists only `propext`, `Classical.choice` and `Quot.sound`.
  `lex_number_eq` (`NumberCorrect.lean`): for `start.val < source.length` and
  `starts_number source start = ok true`, `specEnd (lex_number source start) =
  (numbers (specSrc source) start.val).map Tok.stop`, errors included (the same `UnexpectedByte`
  offset). The proof goes through `Proofs.Lexical.Model` (`NumberModel.lean`), a list-level mirror
  of the Rust that is part of the proof, not of the specification. `NumberScan.lean`:
  `lex_number_model`, the Rust equals `to_spec start (number_m (drop start))`, with one lemma per
  function (`lex_decimal_eq`, `lex_prefixed_eq`, `lex_exponent_eq`, `lex_fraction_eq`,
  `lex_imaginary_eq`, `end_of_number_eq`, `keyword_follows_eq` against `keyword_after_number`,
  `only_zeros_eq`). The longest match of `number_as_read` is proved, not assumed: `ReAlgebra.lean`
  gives regular expressions a language semantics (`den`, `Lang` with `+`, `*` and `star`) under
  which equal languages have equal `longest`, and `longest_G`, the longest match of
  `(_? p)*` is the greedy `Model.run`; `NumberCanon.lean` rewrites `number_as_read` into a
  right-linear form (`den_number_as_read`) whose every state has a closed-form longest match;
  `NumberPrefix.lean` does the same for `base_prefix` and the radix integers, `NumberPaths.lean`
  for `exponent_sign`. `NumberSteps.lean` (`key`: on every path that is not a special error the
  refusal list reduces to the exponent tail), `NumberFacts.lean` (which `NUMBER` words carry `.`,
  `e`, `j` or a radix letter, so `leading_zeros` is `none` or `some 0` exactly when the Rust says),
  `NumberMain.lean` and `NumberWord.lean` give `spec_w_eq`, the specification equals the model for
  every word starting with a digit or `.` and a digit, and `numbers_spec`.
- `lean/Proofs/Lexical/` (Batch 12, part (a), plain string and bytes literals), against
  `lean/Spec/Lexical/Strings.lean`; `#print axioms` on `scan_prefix_eq` and `lex_string_eq`
  lists only `propext`, `Classical.choice` and `Quot.sound`. `scan_prefix_eq`
  (`StringPrefix.lean`): for every source and start, `scan_prefix source start` returns
  `(quote_at, seen)` with `quote_at.val = start.val + (string_prefix (drop start)).length` and
  `seen.val = prefix_bits (string_prefix (drop start))`, where `prefix_bits` (outside `Spec`)
  is the `|||` of the letter bits `b`/`B` 1, `r`/`R` 2, `u`/`U` 4, `f`/`F` 8, `t`/`T` 16; the
  loop is proved against `run`, the greedy scan that stops at the first letter that is not a
  prefix letter or repeats one, and `string_prefix_run` proves that the specification's
  "longest of the first six prefixes with distinct letters" is that scan. `lex_string_eq`
  (`StringLex.lean`): when `scan_prefix source start = ok (quote_at, prefix)` and the byte at
  `quote_at` is `'` or `"`, `specEnd (lex_string source start quote_at prefix) =
  (strings (specSrc source) start.val).map Tok.stop`, errors and offsets included. It needs no
  hypothesis on `interpolation prefix`: for an `f` or `t` prefix the Rust's `literal` is `none`
  and the specification's `incompatible_prefix` holds, and both give `UnexpectedByte start`, so
  the statement is stronger than the plan's. On the way: `prefix_kind` (`StringKind.lean`), the
  Rust's prefix classes (`literal`) are exactly `incompatible_prefix` and `bytes_prefix`, by
  `decide +kernel` over the 3906 lowered letter words of up to 5 letters; `opening_eq`, a quote
  followed by two more of the same opens a triple-quoted string, otherwise a single one;
  `scan_single_loop_eq`, `scan_triple_loop_eq`, `scan_single_eq` and `scan_triple_eq`
  (`StringScan.lean`, `StringTriple.lean`), each loop ends where `res` says: the first held
  byte (`not_ascii` for bytes, `not_utf8` for text) inside `reach`, else the longest match of the
  rest of `shortstring` (resp. `longstring`), else `UnexpectedByte quote_at`; `character_end_eq`
  and `skip_character_eq` against `cend` and `skip`. The longest match and `Re.scanned` are
  proved, not assumed: `StringRe.lean` proves `live_iff` (`live` is exact when every `char`
  class is inhabited, `Classes`), so `scanned` depends only on the language (`scanned_congr`),
  and `step_cons` advances `longest` and `scanned` by one character through a derivative with
  the same language; `StringBody.lean` gives, for `short_body` and `long_body` (the rest of a
  string after its opening quote) and every state the triple loop passes through, the language
  of each derivative (`Body`: a plain byte keeps the state, a backslash moves to `escaped`, the
  derivative at a line feed is contained in the state).
- `lean/Proofs/Lexical/` (Batch 12, part (b), the f-string and t-string middle scanner), against
  `lean/Spec/Lexical/FStrings.lean`; `#print axioms` on `scan_text_eq` and `scan_text_loop_eq`
  lists only `propext`, `Classical.choice` and `Quot.sound`. `scan_text_eq` (`MiddleLoop.lean`):
  for every source, start and context `c`, and every `m : Middle` with `middleOf c = some m`,
  when `c.quote` is `'` or `"`, `specEnd (scan_text source start c) =
  (middle_token m (specSrc source) start.val).map Tok.stop`, errors and offsets included, with
  no size hypothesis. `middleOf` (outside `Spec`) maps a context to the value `text_mode` gives
  for it: part `Text` to `⟨s, false, false⟩`, `Spec` to `⟨s, true, true⟩`, `ResumedSpec` to
  `⟨s, true, false⟩` and `Field` to none, where `s` carries the context's interpolation, raw
  flag, quote, triple flag and opening. So the statement covers every text mode: the literal
  part, a format specification and a resumed one, raw or not, single or triple quote, f or t.
  Its two hypotheses are what `lex_text` is given: its context comes from `text_context`, which
  refuses part `Field`, and a context's quote is the byte at the opening quote that
  `lex_string_start` read. `scan_text_loop_eq`: the loop, at any position and `named` flag,
  equals `scan`, the proof-side model that runs `middle_length.go` from there with that flag and
  then `not_utf8` and `middle_refusal`. On the way: `go_fuel` (the fuel of `middle_length.go`
  does not matter once it covers the input), `text_step`, `text_high` (the bytes of a character
  above `0x7F` are read one at a time and never stop the text, while the Rust reads the whole
  character), `outcome_shift` (`not_utf8` over valid characters then the rest), the longest
  matches of `newline` and `stringescapeseq` on each first bytes, one lemma per branch of
  `skip_text_character` and `skip_escape` (`MiddleModel.lean`), and `middle_token_ok`: when the
  text does not end at once and `middle_token` is `ok`, the token is a middle of the string's
  kind that starts at `i`, ends after it and inside the source.
- `lean/Proofs/Lexical/` (Batch 12, part (c1), the string context stack), against
  `lean/Spec/Lexical/FStrings.lean`, namespace `Proofs.Lexical.Stacks`; `#print axioms` on its
  theorems below lists only `propext`, `Classical.choice` and `Quot.sound`. `stack : Lexer → Stack`
  (`StackMap.lean`) reads `brackets[0..depth)` and the live contexts `contexts[0..context_levels)`,
  innermost first: the brackets above the top context's `depth`, then its `fields` field braces
  (the innermost in the part's field, `Field` as `expression`, `Spec` as `format_spec`,
  `ResumedSpec` as `resumed_format_spec`, the others `resumed_format_spec`), then the string, then
  the same for the contexts below. `StackInv`: `depth ≤ brackets.len()`, `depth ≤ 200`,
  `context_levels ≤ contexts.len()`, `context_levels ≤ 149`, every live bracket is `)`, `]` or
  `}`, and along the live contexts (`Chain`) every quote is `'` or `"`, `fields ≤ 3`,
  `fields ≤ depth`, part `Text` exactly when `fields` is 0, a context's field braces are `}`, each
  context sits at or below the field of the one above it, every context below the top is in part
  `Field`, and a top context outside part `Field` has the lexer's `depth`. `Moves state r spec`:
  the same error, or a state whose one new token is the specification's (kind, start, stop),
  whose `stack` is the specification's stack, which keeps `StackInv`, and whose indentation fields
  and `at_line_start` are unchanged. Under `StackInv state` and room for a token and for `pos + 1`
  (`+ 3` at a closing quote): `start_state_stack` (the start state has `StackInv` and the empty
  stack); `text_context_eq` (`text_mode (stack state)` is `o.bind middleOf` for the context `o`
  that `text_context` returns, which is the top one, outside part `Field`, with quote `'` or `"`,
  so `scan_text_eq` applies); `code_top`, `field_context_eq` (in code mode `field_context` returns
  the top context exactly when the stack starts with `.field .expression`, otherwise the stack is
  empty or starts with a bracket); `strings_closed_eq` (`open_string_at_end (stack state)`);
  `open_eq` and `close_eq` (`open` and `close` equal `operators_in`'s opening branch and its
  `close_bracket` branch); `open_field_eq` (`Spec.Lexical.open_field`, `TooManyNestedFields` and
  `TooManyNestedBrackets` included); `close_field_eq` (`Rbrace` and `(stack state).drop 1`, the
  closing brace of both `interpolated_text` and `close_bracket` on `.field .expression`);
  `lex_string_end_eq` (`interpolated_text`'s closing-quote branch); and `lex_string_start_stack`
  (`fstring_start (stack state) (templateOf kind) s pos`, `TooManyNestedStrings` included), given
  `source.len() + 3 ≤ usize::MAX`, the quote at `quote_at = pos + p.length` for
  `p = string_prefix (s.drop pos)`, `raw = raw_prefix p`, and that the kind's prefix rule
  (`fstringprefix`, or `tstringprefix` for a template) accepts `p`. The length of the
  `FSTRING_START` or `TSTRING_START` match is `start_longest` (`StringStart.lean`): when that
  prefix rule accepts `p = string_prefix w` and a quote `q` follows `p`, the longest match is
  `p.length` plus 3 if the two bytes after `q` are `q`, else 1. `interpolation_prefix_eq`: when
  `prefix = prefix_bits p`, `string.interpolation prefix` gives `(Format, raw_prefix p)` exactly
  when `fstringprefix` accepts `p`, `(Template, raw_prefix p)` exactly when `tstringprefix` does,
  and `none` otherwise. `lex_quoted_stack` (`StackQuoted.lean`): when `scan_prefix source pos`
  returns `(quote_at, prefix)` and a quote sits at `quote_at`, in code mode (`text_mode (stack
  state) = none`), `lex_quoted` moves as the specification's `quoted (stack state) s pos`, its
  choice between `strings` (stack unchanged) and `fstring_start`.
- `lean/Proofs/Lexical/` (Batch 12, part (c2), the f-string text and operator dispatch), against
  `lean/Spec/Lexical/FStrings.lean`, namespace `Proofs.Lexical.Stacks`; `#print axioms` on the two
  theorems below lists only `propext`, `Classical.choice` and `Quot.sound`. Both take only what
  `tokenize`'s main loop has: `StackInv state`, room for one more token, `pos < source.len()`
  (the loop's condition) and `source.len() + 3 ≤ usize::MAX` (as `lex_quoted_stack`).
  `lex_text_stack` (`StackLexText.lean`): when the top live context is `c` and
  `text_mode (stack state) = some m` (`text_context_eq` gives both for the context
  `text_context` returns), `lex_text source state c` moves as
  `interpolated_text (stack state) m s pos`: the closing quote (`FstringEnd` or `TstringEnd`, or
  `UnexpectedByte` when the quote comes inside a field), a field's opening brace, a closing brace
  in a specification, or the middle token with the stack unchanged; the Rust's own `end <= pos`
  refusal never fires. `lex_operator_stack` (`StackLexOperator.lean`): in code mode
  (`text_mode (stack state) = none`), `lex_operator source state` moves as
  `operators_in (stack state) s pos`, whatever the byte at `pos`: opening brackets through
  `open_eq`; `)` and `]` through `closing_bracket_stack` (`UnmatchedBracket` right inside a
  field, else `close_eq`); `}` through `closing_brace_stack` (`close_field_eq` right inside a
  field, else `close_eq`); `:` and `:=` through `lex_colon_stack` (right inside a field a `Colon`
  of width 1, and the field becomes `.field .format_spec`, `colon_field_moves`; otherwise `Colon`
  or `ColonEqual` with the stack unchanged); `!` through `lex_exclamation_stack` (`NotEqual`,
  then `Exclamation` only while a string is open, else `UnexpectedByte`); every other byte
  through `operator_eq`, with `other_kind` showing that the kind it finds is never a bracket or a
  colon. Specification side (`StackOperator.lean`): `code_map` (for a first byte other than `!`,
  `code_symbols` gives the same longest symbol as `OP_outside_fields`, so Batch 11's three-byte
  window applies), `bang_map` (the answer at `!` of `OP` and `OP_outside_fields`). `emit_moves`
  (`StackLexText.lean`): one emitted token with the stack unchanged is a `Moves`, the step names
  and numbers need.
- `lean/Proofs/Lexical/` (Batch 13, part (a), the source checks and the start state), against
  `lean/Spec/Lexical/Encoding.lean` and `Tokens.lean`, namespace `Proofs.Lexical.Lines`;
  `#print axioms` on the three theorems below lists only `propext`, `Classical.choice` and
  `Quot.sound`. None has a hypothesis. `LineMap.lean` holds the map from `Lexer` to `State` that
  the later parts reuse: `colOf` (a Rust `Column` as the specification's), `indentsOf` (`indent`
  on top of the first `levels` entries of `outer_indents`, innermost first), `abs` (`pos`,
  `indentsOf`, Batch 12's `stack`, `at_line_start`, `line_has_token`, `specToks tokens`),
  `leadOf` (a `Scan` as a `Leading`), `IndentInv` (`levels ≤ outer_indents.len()`, the last
  entry of `indentsOf` is the zero column, every other entry has a `tab_to_eight` column above
  0), `Steps r x` (an `Ok` state that maps to `x`'s state through `abs` and keeps `StackInv` and
  `IndentInv`, or the same error) and `specCheck` (a check's result as an `Option LexError`).
  `check_text_eq` (`SourceText.lean`): `specCheck` of `check_text source` is
  `lexical_source_character (specSrc source)`, the first NUL as `NullByte` at its offset, else the
  first byte that does not decode as `UnexpectedByte`, through `check_text_loop_eq` on every
  suffix and `lsc_decode`, which unfolds `lexical_source_character` by one character.
  `check_declaration_eq` (`DeclarationCheck.lean`): with `start = text_start` and `marked` true
  exactly when there is a byte order mark, `specCheck` of `check_declaration` is `encodings`,
  through `scan_run_eq` (each `Run` as a `takeWhile`), `at_coding_eq`, `declared_name_loop_eq`
  (the loop as a `findSome?` over the positions of the line), `declared_name_eq` against
  `encoding_declaration`, `blank_or_comment_eq` against `comment_only_line`,
  `second_line_name_eq`, and `check_name_eq` against `normal_utf_8` and `utf8_alias`
  in `DeclarationName.lean`. The first spelling depends on at most six bytes. The alias
  proof follows the state after each byte of the declared name. The Rust reads the source past
  the end of the line in `at_coding` and the scans; `coding_at_line` shows `coding_at` reads
  nothing past a line feed. `start_state_eq` (`StartState.lean`): `start_state source` steps as
  `match encodings s with | some e => .error e | none => .ok (start s)`, so its state maps
  through `abs` to `start`, the `ByteOrderMark` token included, with `StackInv` and `IndentInv`.
- `lean/Proofs/Lexical/` (Batch 13, part (b), whitespace, joinings, comments and line ends),
  against `lean/Spec/Lexical/LineStructure.lean` and `Tokens.lean`, namespace
  `Proofs.Lexical.Lines`; `#print axioms` on each theorem below lists only `propext`,
  `Classical.choice` and `Quot.sound`. `LineBlanks.lean`: `line_end_width_eq` (no hypothesis):
  `line_end_width source pos` is `(newline.longest (s.drop pos)).getD 0`, through `newline_at`,
  which gives `newline`'s longest match from the bytes at `pos` and `pos + 1`.
  `continuation_end_eq`, with a backslash at `k` (`s.getD k 0 = 92`): `specEnd` of
  `continuation_end source k` is `line_joining s k`, the joining or the refusal at the backslash
  when no line end follows or the input ends after it. `scan_blanks_loop_eq` (hypothesis
  `source.len() - pos ≤ fuel`) and `scan_blanks_eq` (none): `specEnd` of `scan_blanks source
  start` is `between_tokens s fuel start`, with the fuel `code_step` gives, `s.length`.
  `between_tokens_fuel`: any two fuels of at least `s.length - i` give the same answer.
  `line_joining_ok`: a joining ends after its backslash and before the end of the input.
  `LineTokens.lean`: `lex_comment_eq`, with `#` at `pos`, and `lex_newline_eq`, with a line end at
  `pos`, under `StackInv`, `IndentInv` and room for one more token: `lex_comment` and
  `lex_newline` step as `Steps (.Ok st) (.ok (comment s (abs state)))` and
  `Steps (.Ok st) (.ok (newline_token s (abs state)))`, so the new state maps through `abs` to the
  specification's and keeps both invariants. `logical_eq` shows `logical_lines` of the mapped
  stack is the Rust's test `depth == 0 && line_has_token`, through `depth_stack`; `comments_at`
  gives `comments`'s longest match as the run of bytes before the line end, which
  `scan_comment_loop_eq` reads; `blank_past` and `blank_at` give `blank_lines` as the Rust's
  test in `lex_line_start` (the end of the input, a line end or `#`).
- `lean/Proofs/Lexical/` (Batch 13, part (c), indentation), against
  `lean/Spec/Lexical/LineStructure.lean` and `Tokens.lean`, namespace `Proofs.Lexical.Lines`;
  `#print axioms` on each theorem below lists only `propext`, `Classical.choice` and
  `Quot.sound`. `colRes` and `leadRes` map a Rust `Column` or `Scan` result to an `Except` through
  `colOf` and `leadOf`; `leadStep` is one step of `leading_whitespace`. `LineIndent.lean`:
  `advance_eq` (no hypothesis): `colRes` of `advance column byte pos` is `if too_wide (colOf
  column) then .error (.IndentTooWide pos) else .ok (next_column (colOf column) byte)`, for every
  byte. `scan_step_eq` (`end < source.len()`): `leadRes` of `scan_step` is `leadStep` at the byte
  at `end`. `scan_indentation_loop_eq` (`source.len() - end ≤ fuel`) and `scan_indentation_eq`
  (none): `leadRes` of `scan_indentation source start` is `leading_whitespace s s.length ⟨start,
  start, Column.zero, 0⟩`, `IndentTooWide` and the joinings' refusals included.
  `final_column_eq` (none): `colOf (final_column scan) = indentation_level (leadOf scan)`.
  `LineStart.lean`, each under `StackInv` and `IndentInv`: `lex_dedents_eq` (`tokens.len() +
  levels < Usize.max`): `Steps r ((dedent (indentsOf state) (colOf column) at).map (dedentState
  (abs state)))`, `InconsistentDedent` and `InconsistentTabs` included; under `IndentInv` its loop
  pops one entry of `indentsOf` per `Dedent` (`indents_restore`: after `restore_indent` the new
  `indentsOf` is the old one's tail), so `levels` alone is the measure. `lex_indent_eq`
  (`tokens.len() < Usize.max`, `0 < column.tab_to_eight`): `Steps r` of `indentation`'s push
  branch with `top = colOf indent`: `TooManyIndentLevels` when `MAXINDENT ≤ (indentsOf
  state).length` (99 levels open), `InconsistentTabs` when the `tab_as_one` column is not larger,
  else the `Indent` token and `colOf column :: indentsOf state`. `lex_line_start_eq`
  (`tokens.len() + levels < Usize.max`): `Steps r (line_start s (abs state))`, blank lines
  included. So `IndentInv` holds after every state change of the indentation (`restore_inv` for a
  pop, the push of `lex_indent`); it does not mention `pos` or `tokens`, so the other steps keep
  it as it is. `dedent_zero`: under `IndentInv`, `dedent (indentsOf st) Column.zero n =
  .ok (dedents_at_end (indentsOf st) n, [Column.zero])`, so `finish`'s popping while the top is
  above zero agrees with the reference's `dedents_at_end`; `lex_dedents_zero` gives
  `lex_dedents` with a zero column as that state.
- `lean/Proofs/Lexical/` (Batch 13, part (d), the token dispatch), against
  `lean/Spec/Lexical/Tokens.lean`, namespace `Proofs.Lexical.Lines`; `#print axioms` on each
  theorem below lists only `propext`, `Classical.choice` and `Quot.sound`. `LineMoves.lean`:
  `moves_steps` (none but `IndentInv state`): `Moves state r x` gives `Steps r (x.map (abs
  state).emit)`, so a step proved as `Moves` (one new token, the new stack, `StackInv` kept,
  `indent`, `outer_indents` and `levels` unchanged) is the specification's `State.emit` on the
  whole state, errors included. `name_moves` (`StackInv`, `tokens.len() < Usize.max`, `pos <
  source.len()`): `lex_token`'s name block (`lex_name`, then `keyword`, then `emit`) is `Moves
  state r ((identifiers s pos).map (·, stack state))`, the kind being `name_kind` of the name's
  bytes; `number_moves` (the same, and `starts_number source pos = ok true`): the number block is
  `Moves state r ((numbers s pos).map (·, stack state))`. The tests: `is_quote_eq`,
  `is_line_end_eq`, `starts_name_eq` and `starts_number_eq` give the Rust's predicates as Boolean
  values equal to the specification's for every byte, `starts_quoted_eq` (through
  `opening_some`: `opening w` is `some` exactly when `w` starts with a quote) reads
  `starts_quoted` as the byte after `string_prefix`, which is the byte `scan_prefix` returns.
  `LineDispatch.lean`: `lex_token_eq` (`StackInv`, `IndentInv`, `text_mode (stack state) =
  none`, `pos < source.len()`, `tokens.len() < Usize.max`, `source.len() + 3 ≤ Usize.max`):
  `Steps r (next_token s (abs state))` for every byte at `pos`: the quote through
  `lex_quoted_stack`, names and numbers through `name_moves` and `number_moves`, `#` through
  `lex_comment_eq`, a line end through `lex_newline_eq`, anything else through
  `lex_operator_stack`. `lex_token_step` in `Proofs/Dispatch.lean` proves the first-byte
  dispatch equivalent to checking for a name first. `prefix_starts_name`
  proves every prefix letter starts a name, `quote_not_name` excludes plain quotes from
  that branch, and `empty_prefix` justifies skipping the scan on all other bytes. These
  facts recover the priority of quoted strings in `next_token`.
- `lean/Proofs/Lexical/` (Batch 13, part (e), the main loop), against
  `lean/Spec/Lexical/Tokens.lean`, namespace `Proofs.Lexical.Lines`; `#print axioms` on each
  theorem below lists only `propext`, `Classical.choice` and `Quot.sound`. Each takes what
  `tokenize`'s loop has: `Inv source state` of `Tokenize.lean` (for the token count), `StackInv`,
  `IndentInv` and the size hypothesis `2 * source.len() + 2 ≤ Usize.max`. `LineStep.lean`:
  `lex_code_eq` (and `text_mode (stack state) = none`): `Steps r (code_step s (abs state))`, the
  line start through `lex_line_start_eq` when `at_line_start` and `depth == 0` (the
  specification's `!implicit_joining`, through `depth_stack`), whose state keeps the stack
  (`line_start_stack`) and so stays in code mode, then `scan_blanks_eq`, then `lex_token_eq`
  before the end of the input and the state itself at it (`token_tail`). `lex_step_eq` (and
  `pos < source.len()`): `Steps r (step s (abs state))`: `text_context_eq`, then in text mode
  `lex_text_stack` and `moves_steps` (`middle_some`: a context outside part `Field` has its
  `Middle`), else `lex_code_eq`. `LineLoop.lean`: `ends_inside_eq` (no hypothesis):
  `ends_inside_a_line source` is `implicit_terminator (s.drop (text_start s))`. `finish_eq`:
  `specResult (finish source state) = endmarker_token s (abs state)`: an open string through
  `strings_closed_eq`, `UnclosedBracket` while `depth > 0`, the final `Newline` or
  `NonLogicalNewline` (the Rust's `if line_has_token … else if ends_inside_a_line` against the
  specification's `||`, with `logical_eq`), the `Dedent`s through `lex_dedents_zero`
  (`dedents_length`: there are `levels` of them, which leaves room for `EndOfFile`).
  `tokenize_loop_eq` (and `source.len() - pos ≤ fuel`): `specResult (tokenize_loop source state)
  = run s fuel (abs state)`, by induction on `source.len() - pos`, with `lex_step_spec`'s `Inv`
  and progress taken together with `lex_step_eq` by `WP.spec_and`.
- `tokenize_correct` (`lean/Proofs/Lexical/LineLoop.lean`, Batch 13, part (e)):

  ```lean
  theorem tokenize_correct (source : Slice U8) (hsize : 2 * source.length + 2 ≤ Usize.max) :
      tokenize source ⦃ r => specResult r = Spec.Lexical.tokens (specSrc source) ⦄
  ```

  under exactly `tokenize_total`'s hypothesis and no other. `tokenize` returns, and its result is
  the specification's: `Ok tokens` exactly when `Spec.Lexical.tokens` gives `.ok`, with the same
  kind, start and end for every token, `ByteOrderMark`, `Indent`, `Dedent`, `Newline`,
  `NonLogicalNewline`, `Comment` and `EndOfFile` included, and `Err e` exactly when it refuses,
  with the same constructor and offset. `specResult` is injective, so the specification
  determines the Rust's result. The proof chains `check_text_eq`, `start_state_eq` and
  `tokenize_loop_eq` with fuel `source.len()`. `#print axioms tokenize_correct` lists only
  `propext`, `Classical.choice` and `Quot.sound`. What it does not say: the loop of
  `Tokens.lean` (`State`, `step`, `code_step`, `line_start`, `next_token`, `endmarker_token`,
  `run`, `start`, `tokens`), the indentation procedure (`leading_whitespace`,
  `indentation_level`, `indentation`, `dedent`), `between_tokens` and the f-string and t-string
  steps of `FStrings.lean` (`text_mode`, `interpolated_text`, `middle_length`,
  `middle_refusal`, `open_field`, `fstring_start`, `quoted`, `close_bracket`, `operators_in`,
  `open_string_at_end`) are declared executable mirrors of the Rust (Lexical specification), so
  for them the theorem certifies a change of representation (one `State`, a `Stack` for the
  brackets and string contexts, a list of columns for the indentation stack), not agreement with
  a description found apart from the Rust. The parts written from the reference, and CPython's
  refusals stated as their own definitions, are the token rules (`identifiers` over `NAME`, whose
  `xid_start` and `xid_continue` read the same generated ranges as the Rust, `numbers`,
  `OP_outside_fields`, `strings`, `FSTRING_START` and `TSTRING_START`, the middle's
  alternatives), `comments`, `newline`, `whitespace`, `explicit_joining`, `line_joining`,
  `implicit_terminator`, `blank_lines`, `logical_lines`, `dedents_at_end`,
  `lexical_source_character` and `encodings`. The inputs of `logical_lines` and
  `implicit_joining`, `line_has_token` and the depth of Batch 12's `Stack`, are state of the
  mirrored main loop, so where `Newline`, `NonLogicalNewline`, `Indent` and `Dedent` fall is
  decided in the mirror loop: `tokenize_correct` certifies that placement as a change of
  representation, and its agreement with CPython is tested (`make tokens`, `make corpus-tokens`),
  not proved. That the specification agrees with CPython is tested, not proved: the examples in `lean/Spec/Lexical/`, `make tokens` and
  `make corpus-tokens`.
- `parse_total` (`lean/Proofs/Parser/Total.lean`): for every token list with `Room` (a `usize`
  wider than `u32`, and room for two more tokens) and every budget, each of the 294 functions that
  `Returns` lists (the rules on the two recursion cycles and their helpers) returns; the arena only grows by appending, the memo keeps its
  length, and every match ends inside the token list and names a node in the arena.
  `parse_file_total` is the same for `parse_file`.
- `parse_returns` (`lean/Proofs/Parser/Entry.lean`): `parse` never panics, and a tree it returns
  has its root inside the arena. `tokenize_then_parse`: tokenizing and then parsing never panics,
  for every source of `n` bytes with `2 * n + 4 ≤ Usize.max` on a `usize` wider than `u32`.
- `parse_rule_total` (`lean/Proofs/Parser/Dispatch.lean`): `parse_rule` never panics, for every
  rule and every token list with the same size hypothesis as `parse_returns`. It goes through
  one `parse_total` theorem per `dispatch` enum and the four `from_*` conversions, none of which
  is in the mutual group.
- `parse_pass_stmt_spec`: for every budget, `pass_stmt` returns, the arena only
  grows, the memo is untouched and stays correct, and the result agrees with the specification.
  `parse_pass_stmt_rule_spec` is the same in `RuleSpec` form, from the assembly.
- Batch 21, the comparison operator rules (`lean/Proofs/Parser`, 4 files, 928 lines): `PairBase.lean`
  is the pair version of the list combinators (`AgreeP`, `AltSpecP`, `orElseP`, `last_specP`,
  `raw_of_altP`, `viaDescendP`, `desc_pair_step`), `PairLeaf.lean` the two token shapes of a leaf
  (`cmp1_alt`, `cmp2_alt` over `cmpBody`, the body of `compare_pair`), `PairStep.lean` the ten
  `parse_<leaf>_step` and `pass_altP`, `PairCompare.lean` `parse_compare_op_bitwise_or_pair_step`,
  a ten-way `orElseP` chain. `parse_compare_op_bitwise_or_pair_spec` and the ten `parse_<leaf>_spec` are fields of `AllSpec`, each `PairSpec`. A leaf descends
  once in `compare_pair` and calls `bitwise_or` at that budget; `compare_op_bitwise_or_pair`
  descends once and calls each leaf at its own budget.
- Batch 23, part a, the named rules (`lean/Proofs/Parser`, 3 files): `YieldExpr.lean` (`yield_from_alt`, `yield_value_alt` over `preAlt2` and an optional `star_expressions`, `yield_means`, `parse_yield_expr_step`), `Expressions.lean` (`parse_expressions_step`, the tuple, single and pass alternatives over `expression`, copied from the `star_expressions` files) and `StarNamedExpression.lean` (`parse_star_named_expression_step`, a `prefix_alt` over `bitwise_or` then `named_expression`).
- Batch 23, part b, `star_named_expressions` (`StarNamedLoop.lean`, `StarNamedExpressions.lean`): the dedicated loop `repeat_star_named_expression` and `parse_star_named_expressions_step`, a gather `','.star_named_expression+ [',']`, stated with `ListSpec`. The first item consumes a token by `specAns_adv`: `Spec.Rule.advances` (generated by `tools/gen_lean_grammar.py` as the greatest set of rules whose every alternative has a non-staying item once the rules of the set count as advancing, 199 of 199 today) is sound against `exec` (`exec_advW`, `run_adv`, `parseRule_adv` in `lean/Proofs/Grammar.lean`, with `Peg.mayStayW` in `Spec/Peg.lean`), so every match of every rule ends to the right of its start. `HitOkL` keeps its clause `len + pos <= end or len = 1`, which the statement rules use.
- The step lemmas and the assembly (`lean/Proofs/Parser`): a step lemma `parse_<rule>_step` for each rule (`RuleSpec`, or `ListSpec`, `StmtSpec`, `FileSpec` for the list rules and `file`, Proof template); `allSpec` (`Assembly.lean`), the induction on the budget that gives `parse_<rule>_spec` for every rule, each `∀ b, RuleSpec toks src .<rule> parse_<rule> b` (or its variant) under `Room toks`: the rule returns, the arena only grows, the memo stays correct and the result is the specification's, "no match" exactly when the spec does not match and a hard failure exactly when the spec fails. `parse_file_correct` and `tokenize_then_parse_correct` are stated with `FileAgrees` over the full grammar (Known gaps says what it leaves out), `tokenize_then_parse_correct` (`tokenize` then `parse`, with `tokenize_correct`'s statement for the first), and `parse_file_no_too_deep`.
- The check pass (`lean/Proofs/Check*.lean` and `lean/Spec/Checks.lean`, see Check pass): `check_mixed_bytes_correct`, `check_conversions_correct`, `check_escapes_correct`, `check_int_digits_correct`, `check_future_imports_correct` and `check_complex_parts_correct` prove each Rust check equal to the specification's proposition; `check_correct` proves `check` refuses exactly when `Spec.check` does on a tree that `Means` a module; `parse_checked_correct` and `tokenize_then_parse_checked_correct` give `parse_checked` and the tokenizer followed by it their `CheckedAgrees` statements, with the hypotheses of `parse_file_correct` and `tokenize_then_parse_correct`. No statement about `parse` changed.
- `grammar_fuel_enough`, `grammar_fuel_stable`, `parseRule_fuel_stable`
  (`lean/Proofs/Grammar.lean`, statements under The grammar in Lean): on the full grammar,
  every rule at every position up to `toks.length` returns a result at fuel
  `(toks.length + 1) * Rule.count`, and any larger fuel gives the same result.
- `lean/Spec/Examples.lean`: 72 `example` checks by `decide +kernel`, where the specification parses a small program into the tree `ast.parse` gives, or refuses it, on the full grammar `Spec.pythonGrammar`.

Not proved: that the specification of `lean/Spec/Lexical/` agrees with CPython's tokenizer. That
is only tested, by its examples run through python3.14, and for the Rust by the unit tests,
`make tokens` and `make corpus-tokens` against CPython. The rules for names, keywords, numbers and
operators are specified in `lean/Spec/Lexical/` (Lexical specification), with 84 checks in
`lean/Spec/Lexical/Examples.lean`; strings, f-strings and t-strings in `Strings.lean` and
`FStrings.lean`, with 92 checks in `lean/Spec/Lexical/StringExamples.lean`; line structure, the
source checks and the whole token sequence in `LineStructure.lean`, `Encoding.lean` and
`Tokens.lean`, with 41 checks in `lean/Spec/Lexical/TokenExamples.lean`. `tokenize_correct`
proves `tokenize` equal to `Spec.Lexical.tokens`, errors included; where the specification
mirrors the Rust (the loop of `Tokens.lean`, the indentation procedure, `between_tokens` and the
f-string steps of `FStrings.lean`), that equality is a change of representation and checks
nothing against a description written apart from the Rust. For the parser: that
the specification agrees with CPython's grammar (only tested, by the unit tests in `parser.rs`,
the examples in `lean/Spec/Examples.lean`, `make ast` and the differential runs), the gaps listed at the end of Proof template.

## Proof cost

Final figures, counted on 2026-12-16 on the tree after Batch 72 (`wc -l` per tracked file; "outside
tests" stops each Rust file at its first `#[cfg(test)]` line).

- Rust in the verified crate `crates/seedbed_python/src`: 33 files, 17387 lines outside tests (20665 in
  all). 3147 lines are generated (`tree.rs`, `lexer/xid.rs`, `parser/dispatch.rs`). `check.rs` is 1150
  lines outside tests (1579 in all). Tests and examples outside `src`: 23 files and 6248 lines under
  `tests/`, 3 examples (`tokens`, `tree` and `bench`). The crate has 422
  `#[test]` functions in all. Tools: 13 files in `tools/`, 2415 lines of Python and shell.
- Fixtures: 1897 files in `resources/ast` (26 groups), 868 in `resources/reject` (25 groups), 67 in
  `resources/tokens` and 74 in `resources/tokens_reject`.
- Generated Lean, `lean/SeedbedPython`: 34616 lines (`Funs.lean` 33097, `Types.lean` 1519). The
  recursive functions are two `mutual` blocks of 322 and 55 `partial_fixpoint` definitions
  (`Funs.lean` lines 5129 to 18472 and 21148 to 23474); 456 `partial_fixpoint` lines in the file.
- Hand-written Lean: 707 files and 125739 lines, of which `lean/Spec/Grammar.lean` (2431 lines) is
  generated. Specification `lean/Spec`: 25 files, 7792 lines (`lean/Spec/Lexical`: 14 files, 1569
  lines). Proofs `lean/Proofs`: 682 files, 117947 lines: the parser `Proofs/Parser` 563 files and
  92483 lines, the lexical proofs `Proofs/Lexical` 62 files and 15733 lines, the check pass `Proofs/Check*`
  45 files and 5231 lines, and 12 other files (the tokenizer's proofs and `Grammar.lean`) with 4500
  lines. About 5750 `theorem` and `lemma` declarations start a line in `lean/Proofs` and `lean/Spec`. No
  `sorry`, `axiom`, `admit`, `native_decide`, `omega` or `set_option` in the hand-written Lean (`make
  verify` greps for them), and `#print axioms` on the headline theorems lists only `propext`,
  `Classical.choice` and `Quot.sound`.
- Build, Apple M1 Max, 10 cores, a machine shared with other work (load average 7 to 150 during the
  runs: the translation itself loads the machine, the rest was other work). One command, `make verify`,
  does not fit the 10 minute limit of a foreground command here, so the parts were measured:
  - `make translate` (Charon, then Aeneas): 182 s wall, 1255 s user, 9 s system.
  - Cold `lake build --wfail` of the three libraries (`rm -rf lean/.lake/build`, with Mathlib in
    `lean/.lake/packages` and the Aeneas library build kept), 5031 jobs, run in two foreground steps
    because of the limit: 560 s (interrupted at job 4189) then 419 s to finish, 979 s wall, about 3660 s
    user and 1020 s system (the CPU of the interrupted jobs is partly lost and they ran again, so the
    figures are within a few percent).
  - So a cold `make verify` is about 1160 s wall (19 minutes), about 4900 s user and 1030 s system. A
    change to any Rust file of the verified crate regenerates `Funs.lean` and rebuilds everything that
    imports it, which is most of the proofs; a change that touches only Lean files rebuilds only what
    depends on them. Warm, with the Lean built, `make check` (everything the pre-commit hook runs) took 249 s wall,
    1265 s user and 32 s system for a commit that changed no Rust under `src` and no Lean; the
    translation is 182 s of it and `lake build` a few seconds.
  - The slowest modules cold (Built times): `SeedbedPython.Funs` 195 s, `Spec.CheckExamples` 158 s,
    `Spec.CheckExamplesComplex` 127 s, `Spec.CheckExamplesFuture` 97 s, `Spec.Examples` 83 s,
    `Spec.CheckExamplesEscape` 69 s, `Proofs.Parser.TotalB` 48 s, `Proofs.Parser.TotalA` 46 s,
    `Proofs.Lexical.Xid` 43 s, `Proofs.Lexical.Names` 24 s.
- Check pass cost at run time: about 6 percent of `parse` (Speed).
- The pre-commit hook runs `make check`, which includes `make verify`, so a commit costs at least the
  warm figure above.

## History of the batches

The notes below were written as each batch landed, newest first. They are history: counts, stub and `StubsAgree` language, "not yet written" remarks and "the proofs are the next batch" refer to the state at that batch. Where they disagree with the sections above, the sections above are right.

### Notes on the work of each batch

Batch 71 (speed and the final write-up): `examples/bench.rs`, `tools/bench.py` and `make bench`; the Speed, Status and Proof cost sections were rewritten for the final state and the per-batch notes moved here. No Rust in `src`, no Lean and no theorem changed.

Batch 72 (the check pass, parts 1 to 9): `check.rs` is new (1150 lines outside tests, 1579 in all) with
`parse_checked` and `check` exported from `lib.rs`, and `examples/tree.rs` calls `parse_checked`. The
specification is `lean/Spec/Checks.lean` (293 lines) and four example files (273 lines, 186 checks); the
proofs are 45 files `lean/Proofs/Check*.lean` (5231 lines, the biggest `CheckComplexSem` and `CheckInt` at
290 and 269, `CheckedFile`, `CheckedFileChain` and `CheckedFileTokenize` hold `CheckedAgrees`, `check_correct`,
`parse_checked_correct` and `tokenize_then_parse_checked_correct`). `theorems.txt` gained 45
names. No statement of an existing theorem changed and `parse` is untouched; `MAX_DEPTH`
is unchanged because the pass has no recursion. Fixtures: 120 under `resources/reject/checks` and 143
under `resources/ast/checks`. `make ast`: 1897 fixtures match `ast.parse`, 868 refused by both;
`make corpus-ast`: 1863 match, 4 refused by both, 3 refused by design (not UTF-8), 0 different.
Differential runs of `ast.parse` against `parse_checked` (release build): 36075 mutated programs of the
stdlib and the fixtures (three seeds, 15 percent of the mutations replace a string with one of a list of string
literals with escape, conversion and mixing errors) and 25000 programs from the targeted generator of
`__future__` imports and complex literal patterns (`match` nested in every compound statement): no
difference except the two gaps at the time (unknown `\N{foo}` names, since fixed, and a leading U+FEFF character, which seedbed
reads as a byte order mark). Cost, release build, Apple silicon, a machine shared with
other work (load average 30 to 50 at the time, minimum of 7 runs a file, the whole standard library
without `site-packages`, 1863 files, 36.5 MB, 6.4 million tokens, tokens computed once): `parse` 1250 to
1271 ms, `parse_checked` 1332 to 1342 ms, so the pass adds 70 to 82 ms, 5.6 to 6.5 percent; `check` alone
given the parsed tree 58 ms, split into `check_mixed_bytes` 11.3 ms, `check_conversions` 6.6 ms,
`check_escapes` 18.2 ms, `check_int_digits` 4.0 ms and `check_future_imports` with
`check_complex_parts` 14.3 ms. One concatenation of the 100
largest standard library files without `__future__` imports (13.3 MB, 2.4 million tokens): `parse` 689 ms,
`parse_checked` 787 ms, `check` 53 ms (7.7 percent of `parse`), of which the marking sweep of
`check_complex_parts` with `check_future_imports` 22 ms: it scans the arena once a round and repeats
until the number of marks stops growing, so it costs the arena length times the number of rounds. The timings were taken with a throwaway benchmark that is not committed.

Batch 70 (the whole file over the full grammar): `parse_file_correct`, `parse_file_no_too_deep` and `tokenize_then_parse_correct` are stated with `FileAgrees` over `Spec.pythonGrammar`, with the same hypotheses as before. The stub machinery is gone: `Spec.Stubs`, `noMatchStubs`, `pegenStubs`, `Rule.written`, `Rule.isStub`, `spine`, `lean/Spec/Spine.lean`, `StubsAgree`, `stubsAgree_noMatch`, `parse_file_correct_of_stubs`, `unfold_stubs`, the `not_yet` helper and `tools/gen_stubs.py`. No step lemma, `RuleSpec`, `Agrees`, `MemoCorrect`, `AllSpec` or `parse_<rule>_spec` takes a stub parameter any more. All 199 rules are written and proved, and `pending_functions.txt` and `pending_proofs.txt` are empty.

Batch 51 (proofs of the loop and try rules): `parse_with_item_spec` is `RuleSpec`, `parse_finally_block_spec`
is `ListSpec`, `parse_except_block_spec`, `parse_except_star_block_spec`, `parse_for_stmt_spec`,
`parse_with_stmt_spec` and `parse_try_stmt_spec` are `StmtSpec`; all seven are fields of `AllSpec`, in
`theorems.txt`, and left `pending_proofs.txt`. `StubsAgree` lost `with_stmt`, `for_stmt` and `try_stmt` and has
4 fields left: `type_params`, `function_def`, `class_def` and `match_stmt`. `compound_stmt` now reads
`with_stmt`, `for_stmt` and `try_stmt` from the induction instead of `StubsAgree`. 138 rules are written and
61 are stubs. No statement of an existing top-level theorem changed. The proofs follow the Rust of Batch 50, so
`except_block` and `except_star_block` are proved with their head helpers and `handler_body` (`HandlerBody`,
`ExceptAlts`, `ExceptClauses`, `ExceptNamed`). The skip of the third alternative is proved in `ExceptClauses`
(`expression_ends_at_spec` reads the memo entry through `MemoCorrect`, `types_clause_agree` takes as hypothesis
that the first alternative's sequence fails, `sq_types_skip` turns that into the failure of the third), and
`ExceptAlts` has `AltsOkSC` and `altChain_specS_ctx`, an alternative chain whose later alternatives may assume that
the earlier ones failed; the statements of both step lemmas did not change. `Spec.Examples` gained seven checks (`for`, `async for`, `with ... as`,
`try ... except E as e`, `except*`, `try/except/else/finally`, and the refusal of a `for` header without its
colon), each compared by hand with `ast.parse` positions of python3.14.

Batch 49 (proofs of the branch rules): `parse_block_spec`, `parse_decorators_spec`,
`parse_else_block_spec` are `ListSpec`, `parse_if_stmt_spec`, `parse_elif_stmt_spec`,
`parse_while_stmt_spec` and `parse_compound_stmt_spec` are `StmtSpec`; all seven are fields of
`AllSpec`, in `theorems.txt`, and left `pending_proofs.txt`. `StubsAgree` lost `compound_stmt` and
gained `function_def`, `class_def`, `with_stmt`, `for_stmt`, `try_stmt` and `match_stmt` (7 fields
with `type_params`). Those six are `StmtSpec`, not `RuleSpec`, because the real rules end after a
`Dedent`; `compound_stmt` calls them through `StmtSpec`, which also lets a stub be replaced without
changing `compound_stmt`'s proof. No statement of an existing top-level theorem changed.

Batch 50 (the loop and try rules, Rust): `for_stmt`, `with_stmt`, `with_item`, `try_stmt`, `except_block`,
`except_star_block` and `finally_block` (in `compound.rs`; `finally_block` returns `Step<Vec<NodeId>>` like
`else_block`) are written, 138 rules in all, 61 stubs. `for_stmt` and `with_stmt` read the optional `async` in
one function (`flavor_at`, the enum `Flavor`): the plain and `async` alternatives start with different tokens,
so the factoring accepts the same inputs. `for_stmt` has no code for the cut: after `in` a failure is a no
match, as the `async` alternative cannot start. `try_stmt` parses `'try' &&':' block` once and then tries
`finally_block`, `except_block+`, `except_star_block+` in grammar order, each followed by the optional `else`
and `finally` (`try_tail`); the three alternatives of the grammar differ only after the block, and the block is
a function of its position. `except_block` and `except_star_block` try `expression ':' block`, `expression 'as'
NAME ':' block`, `expressions ':' block` and, for `except_block`, the bare `':' block` in grammar order. The third
alternative skips its `block` when `expression` at the same start (read from the memo, `expression_ends_at`, with
no new call) ended where `expressions` ends, at the same colon: the first alternative ran `block` there already and
it matched nothing, so `except A:` nested with an error inside costs one parse of the inner block a level, not two;
a `block` that fails with an error propagates as before. `tests/loop_try_rules.rs` refuses 40 nested levels of each handler, loop, `with` and `try` header with an error innermost, in under 2 s. `with_stmt` tries the parenthesised head, then the plain head, and skips the second block
when its head ends at the colon the first already ran `block` after (`block_was_tried`), so `with (a):` nested
with an error inside costs one parse of the inner block a level, not two; `with_item` parses `expression`
once and then looks for `'as' star_target &(',' | ')' | ':')`. `Separated` gained `CommaWithItem`. Nodes ending on a block use
`finish_solid`. Not refused by the rules, as in CPython's actions: `try` with `except` and `except*` mixed
(the `except*` after a plain handler stays unparsed, so the file is refused at it anyway), and
`CHECK_VERSION`. Depth (debug, spawned thread, each at 99 levels of the block shape accepted by the lexer):
`for`, `async for`, `with`, `with (x as y, z)`, `try/finally`, `try/except`, `try/except*`, `try/except/else/finally`,
a `try` nested in a handler and a mix of the five block keywords all accept 99 levels, needing 423 to 758 KiB;
with an expression of parentheses in a header the accepted depth is 38 (`for x in`, `with (x as y)`, `except`,
`except*`), 39 (`for` target, `with`, `with ... as`), 37 (`except (A, ...`), 36 (`for x in (a, ...`), at most 870
KiB; 90 nested blocks with `y = ((x))` in the body accept 16 parentheses, a `try` nested in a handler at 99
levels 9 (950 KiB, the largest figure, under the 1024 KiB half of a 2 MiB thread). `make translate` gives no
external function and no `axiom`; `Funs.lean` is 25829 lines, `Types.lean` 1346, the first `mutual`
block 270 functions, the second 41 (1656 lines, from 15 and 605).

Batch 48 (the branch rules): `compound_stmt` (in `statement.rs`, where its stub was), `block`,
`decorators`, `if_stmt`, `elif_stmt`, `else_block` and `while_stmt` (in `compound.rs`) are written,
131 rules in all, 68 stubs. The new cycle `statement -> compound_stmt -> if_stmt -> block ->
statements -> statement` costs 5 budget units a level (each rule calls `descend` once; the helpers
`branch`, `block_indented`, `if_chain`, `compound_*` do not). Aeneas puts it in a second `mutual`
block of 15 functions (605 lines), after the 268 of the expression cycle; `Funs.lean` is 24452
lines, `Types.lean` 1310. See the Batch 48 entry in Proof cost for the measurements.

The spine audit (batch 18): the 28 written rules match their non-`invalid_*` alternatives in
`python.gram`; a differential run of 24000 random programs against `ast.parse` found no
difference. Alternatives that reach only stubs have no fixture: the alternatives of `compound_stmt` other than `if` and `while`, the optional `type_params` of `type_alias`, `function_def_raw` and `class_def_raw` (`def f[T]()`, `class C[T]:`, reached only through `type_params`, which Batch 59 proved; they now have fixtures under `resources/ast/type_param`), and the alternatives of `expressions`, `star_named_expressions` and `star_named_expression` that reach them (tested with `parse_rule` in `tests/named_rules.rs`).

Every grammar rule has a `parse_<rule>` function (Batch 17): 191 written in full (the 28 of the spine, the
11 comparison operator rules, `expressions`, `yield_expr`, `star_named_expressions`, `star_named_expression`, the display rules `tuple`, `list`, `set`, `slices`, `slice`, the dict rules `dict`, `double_starred_kvpairs`, `double_starred_kvpair`, `kvpair` and the comprehension rules `for_if_clauses`, `for_if_clause`, `listcomp`, `setcomp`, `genexp`, `dictcomp`, `arguments`, `args`, `kwargs`, `starred_expression`, `kwarg_or_starred`, `kwarg_or_double_starred` and the nine string rules `string`, `strings`, `fstring`, `fstring_middle`, `fstring_replacement_field`, `fstring_conversion`, `fstring_full_format_spec`, `fstring_format_spec`, `annotated_rhs` the six `tstring` rules, `default` and the eleven lambda rules `lambdef`, `lambda_params`, `lambda_parameters`, `lambda_slash_no_default`, `lambda_slash_with_default`, `lambda_star_etc`, `lambda_kwds`, `lambda_param_no_default`, `lambda_param_with_default`, `lambda_param_maybe_default` and `lambda_param`, and the six target rules `star_targets`, `star_targets_list_seq`, `star_targets_tuple_seq`, `star_target`, `target_with_star_atom`, `star_atom`, and the seven rules `single_target`, `single_subscript_attribute_target`, `t_primary`, `t_lookahead`, `del_targets`, `del_target`, `del_t_atom`, and the five rules `assignment`, `augassign`, `return_stmt`, `break_stmt`, `continue_stmt`, `global_stmt`, `nonlocal_stmt`, `del_stmt`, `yield_stmt`, `assert_stmt`, `type_alias`, and the nine import rules, the seven branch rules and the seven loop and try rules `for_stmt`, `with_stmt`, `with_item`, `try_stmt`, `except_block`, `except_star_block`, `finally_block`, and the fourteen parameter rules `params`, `parameters`, `slash_no_default`, `slash_with_default`, `star_etc`, `kwds`, `param_no_default`, `param_no_default_star_annotation`, `param_with_default`, `param_maybe_default`, `param`, `param_star_annotation`, `annotation`, `star_annotation`, and the five definition rules `function_def`, `function_def_raw`, `func_type_comment`, `class_def`, `class_def_raw`, and the six type parameter rules `type_params`, `type_param_seq`, `type_param`, `type_param_bound`, `type_param_default`, `type_param_starred_default`, and the seven literal pattern rules, and the nine match rules, and the seven capture pattern rules, and the five sequence pattern rules), 8 `not_yet()` stubs, listed in `pending_functions.txt`. The stubs stay inside the translation: `make translate`
took 34 s and Aeneas's own time 34 s after (49 s and 48 s before, both on a loaded machine), and
the proofs needed no change.

The per-rule entry point (`parse_rule`, `Rule`, generated `parser/dispatch.rs`) replaced the
`expect(dead_code)` exception on stubs. It added 71 lines of hand-written Rust to `parser.rs`, 938
generated lines and 84 lines of tests, and removed 145 attribute lines. The mutual group stays at
71 functions (2815 lines): the dispatcher calls the rules and nothing calls it back. `Funs.lean`
grew from 11464 to 13152 lines and `Types.lean` from 793 to 1131. Hand-written Lean: 302 lines in
`Proofs/Parser/Dispatch.lean` and 18 more in `Entry.lean` (`parse` now calls `start_parser`, shared
with `parse_rule`). `make verify` on a machine under load 55 to 500: baseline warm 358 s wall, 186 s
user and cold 1277 s wall, 783 s user plus 215 s system; after warm 91 s wall and cold 270 s wall,
962 s user plus 148 s system. The runs are not comparable in wall time; cold user plus system CPU
grew about 11 percent. `Proofs.Parser.Dispatch` builds in about 10 s.

### Cost notes of each batch

Totals recounted at Batch 19 (the spine proved); the items below keep the figures of their own
batch. Lines are `wc -l`; "outside tests" stops each file at its first `#[cfg(test)]` line.

- Rust in the verified crate `crates/seedbed_python/src`: 8921 lines outside `#[cfg(test)]`
  modules, 11148 in total, generated files (`tree.rs`, `lexer/xid.rs`, `parser/dispatch.rs`)
  included. The parser (`parser.rs`, `parser/*.rs`, `tree.rs`) is 5324 and 6059 of them at Batch 19: 28 rules
  written, 171 stubs; now 163 written and 36 stubs (170 and 29 after the literal pattern rules, 179 and 20 after the match rules, 186 and 13 after the capture pattern rules, 191 and 8 after the sequence pattern rules). Batch 19 changed no Rust.
- Generated Lean, `lean/SeedbedPython`: 14378 lines (`Funs.lean` 13247, `Types.lean` 1131). The
  recursive functions are one `mutual` block of 114 `partial_fixpoint` definitions and 4357 lines
  (`Funs.lean`; 161 and 6191 lines after the string rules, Batch 33, 175 and 6766 after the tstring rules, Batch 34, 175 and 6786 after the format spec fix, 199 and 7815 after the lambda rules, Batch 36); it had 106 and 4031 lines before the dict rules, 71 and 2815 lines from Batch 17 to Batch 19 and 88 and 3315 before the display rules.
- Hand-written Lean, recounted at Batch 19: 42664 lines in 187 files. Specification `lean/Spec`:
  5521 (21 files, of which `lean/Spec/Lexical` 1569). Proofs `lean/Proofs`: 37143 (166 files), of
  which the parser, `lean/Proofs/Parser`, 17140 (92 files: Batch 19 wrote about 12200 lines, the
  step lemmas, the combinators of the templates and the assembly), the lexical proofs
  `lean/Proofs/Lexical` 15733, and the tokenizer's files directly in `lean/Proofs` 4270.
- `make verify` on an Apple silicon Mac, a machine shared with other work: cold 232 s wall (1064 s
  user, 251 s system), 3991 jobs, measured with `rm -rf lean/.lake/build && time make verify`
  while the load average was 14 at the start and 18 at the end (1 minute; 30 over 5 minutes);
  warm 42 s wall (304 s user), `time make verify` again with nothing changed, load 16 at the
  start and 49 at the end. Cold means after `rm -rf lean/.lake/build` only, with Mathlib in
  `lean/.lake/packages`, the Aeneas library build in `.tools/aeneas` and the Charon cargo cache
  kept; the warm run is nearly all Charon and Aeneas (`make translate`). Wall times move with the
  load; user time is the steadier figure. The slowest modules cold (Built times of `lake build`):
  `Spec.Examples` 49 s, `Proofs.Lexical.Xid` 34 s, `Proofs.Parser.Total` 31 s,
  `Spec.Lexical.StringExamples` 20 s, `Spec.Lexical.TokenExamples` 17 s, `Proofs.Lexical.Names`
  16 s, `Proofs.Parser.Pass` 15 s. The slowest file Batch 19 added is `Proofs.Parser.AtomStep`
  (10 s), then `Binary` (9.8 s) and `SimpleStmt` (7.7 s); `Proofs.Parser.Assembly` builds in
  2.6 s and `Proofs.Parser.File` in 2.3 s.
- Batch 24 (display rules `tuple`, `list`, `set`, `slices`, `slice`) Rust: `parser/display.rs` holds `parse_slice`, `expression.rs` the other four, `action.rs` gained `seq_insert_in_front`, `Separated` gained `CommaSliceOrStarred`; the mutual block grew from 88 to 106 `partial_fixpoint` definitions and 3315 to 4031 lines, no external function and no `axiom`. A parenthesis level now costs 20 budget units, so `ACCEPTED` fell from 42 to 40. Lean groundwork: `Rule.written` arms, the five actions in `Actions.lean` (new `Node.list`, `Node.set`, `Node.slice`), their `meaning` arms in `Bridge.lean`, the `slice` rank in `Step.lean`.
- Batch 26 (dict rules `dict`, `double_starred_kvpairs`, `double_starred_kvpair`, `kvpair`) Rust: `dict` stays in `expression.rs` and the three pair rules in `display.rs`; a pair is `(Option<NodeId>, NodeId)` (key `None` for `**x`) and the pairs are `(Vec<Option<NodeId>>, Vec<NodeId>)`, the keys and values `_PyPegen_get_keys` and `_PyPegen_get_values` give, built with `Tree::push_optional_list` and `add_list`; the gather has its own loop `repeat_pairs` over `PairSequence` because `Sequence` holds node ids only. `RuleValue` gained `Pair` and `Pairs`, `tools/gen_dispatch.py` the wrappers `from_pair` and `from_pairs`. The mutual block grew from 106 to 114 `partial_fixpoint` definitions and 4031 to 4357 lines, no external function and no `axiom`. A level of `{1: {1: ...}}` costs about 22 budget units, `{**{**...}}` about 15; the deepest accepted input of each shape (38 and 57 levels) needs between 880 and 900 KiB of debug stack on a spawned thread, within the 916 KiB above, so `MAX_DEPTH` is unchanged. Lean groundwork: `Rule.written` arms, the four actions in `Actions.lean` (new `Node.dict`, `Value.pair`, `Value.pairs`), the ranks 43, 42 and 41 in `Step.lean`.
- Batch 27 (proofs of the dict rules): `parse_dict_spec`, `parse_double_starred_kvpairs_spec`, `parse_double_starred_kvpair_spec` and `parse_kvpair_spec` are fields of `AllSpec` and left `pending_proofs.txt`; `StubsAgree` lost `dict`. `View` has a fourth list, `olists` (the arena's `optional_lists`), so `View.Sub`, `View.Big` and `View.push` cover it, `meaning` reads a `Dict`'s keys through `slice v.olists`, and `add_optional_list_content` (`OptList.lean`) is the content lemma of `add_list_content` for it. The pair rules return a tuple, not a `NodeId`, so `KvBase.lean` states the convention C statement once for any hit type: the class `Hitty T` (`bound`, `mean`, `grow`), `HitOkG`, `AgreesG`, `PostG`, `SpecG` and `orElseG`, `AltSpecG`, `raw_of_altG`, `viaDescendG`, `desc_g_step`; the older `PairSpec` stack of `compare_op_bitwise_or_pair` is kept as it is (generalising it in place broke the `rfl` of `parse_compare_op_bitwise_or_pair_eq`, whose matchers are not defeq to the generic ones). `KvInst.lean` has the two instances (a pair means `.pair ko n` with `MeansO`, the pairs mean `.pairs ks vs` with `MeansOAll` and `MeansAll`); `KvPair.lean`, `KvPair2.lean`, `KvGather.lean` (the gather over `double_starred_kvpair`, `GD`, `gatherKD`), `KvLoop.lean` (`repeat_pairs_loop` against `GD`, `CollectsD`), `KvRules.lean` (`double_starred_kvpairs`), `KvDict.lean` (`dict_means`, `dict_tail_spec`) and `KvDictRule.lean` (`dict`) hold the step lemmas, about 1850 lines of hand-written Lean; `Total.lean` gained `auto_kv` and the four `_total` lemmas, `Spec.Rule.rank` 43, 42 and 41 for the pair rules. Known gap: `Means` does not check that a `Dict`'s key and value counts agree beyond what `meaning` reads.
- Batch 28 (comprehensions, Rust and groundwork) Rust: `for_if_clauses` (a `Vec<NodeId>`, the loop `repeat_for_if_clause`) and `for_if_clause` (`clause_after_for` builds the `Comprehension` node from `async`/`for` to the last `if` condition, with `repeat_if_condition`) are in `parser/comprehension.rs`; `listcomp`, `setcomp`, `genexp` (`genexp_element`) and `dictcomp` stay in `expression.rs`; `dictcomp` reads `kvpair` and refuses a `None` key. The cut after `in` has no code: the second alternative cannot match when the first reached it. `star_targets` is still a stub, so no comprehension parses from a file and `resources/ast/comprehension` holds no fixture (only `resources/reject/comprehension`); `tests/comprehension_rules.rs` has the shape tests marked `#[ignore = "star_targets is a stub"]`, run with a throwaway `star_targets` that reads one name, and the 22 fixtures matched `ast.parse` the same way; both come back when `star_targets` lands. Depth, measured with that throwaway: a nested `[x for x in [x for x in ...]]` (and the generator, set and dict forms) accepts 44 levels, `[[[x for x in y] ...` and `{x: {x: ...` 38; the deepest accepted input needs 970 KiB (`x | [x for x in ...`) to 980 KiB (`[x for x in y if x | [...`) of debug stack and under 280 KiB in release, so `MAX_DEPTH` is unchanged. The mutual block gained 12 members. Lean groundwork: `Rule.written` arms, `Node.comprehension` and the six actions (`ListComp`, `SetComp`, `GeneratorExp`, `DictComp` as `Node.ext`), `meaning` arms in `Bridge.lean`, ranks 23 (`for_if_clauses`) and 22 (`for_if_clause`), the totality lemmas in `Total.lean` and `Helpers.lean` (`parse_star_targets_total`), `star_targets` in `StubsAgree`, and `Examples.lean` runs the generator and list comprehension through a `star_targets` that reads one name. The step lemmas and `Assembly.lean` are Batch 29.
- Batch 29 (proofs of the comprehension rules): `parse_for_if_clauses_spec`, `parse_for_if_clause_spec`, `parse_listcomp_spec`, `parse_setcomp_spec`, `parse_genexp_spec` and `parse_dictcomp_spec` are fields of `AllSpec` and left `pending_proofs.txt`; `StubsAgree` lost `genexp`, `listcomp`, `dictcomp` and `setcomp` and gained `star_targets` (a stub `for_if_clause` calls, 17 fields then). The mutual block is 126 `partial_fixpoint` definitions and 4928 lines. New files in `lean/Proofs/Parser`: `CompBracket` (`listcomp` and `setcomp`, one `comp_alt` over the opening and closing token), `CompGenexp`, `CompDict`, `CompClauses` and `CompForIfClauses` (`for_if_clauses`, the `plus` of `for_if_clause`, a `ListSpec`), `CompIfLoop` (the loop of `if` conditions, `repeat_if_loop_step`), `CompClause` (the spec side of the cut: `SQC`, `SQx`, `SQCx`, `kx`, `kxC`, and the `star_*`, `cc_*` lemmas that turn a callee's answer into an `Agree` of the sequence around it) and `CompForIfClause` (`for_if_clause`). The cut after `in` is local to the specification: after it a failing item makes `execSeq` return `cutFail`, which `chooseNext` turns into a failure of the whole rule, and that is the answer of the Rust, since the other alternative cannot start where the first reached `in`. `for_if_clause` is split in three layers (`clLoopRun`, `clAfterIn`, `clBody`) because one theorem for all of it exceeds the heartbeat limit, which `set_option` cannot raise here; a `cc_err` call needs its `Q` given explicitly, or the unifier times out.
- Batch 56 (definition rules, Rust and groundwork): `function_def`, `function_def_raw`, `func_type_comment`, `class_def` and `class_def_raw` are written in full in `parser/definition.rs`. Each shared head is parsed once: `function_def` is `decorators` then one call of `function_with_decorators` at the end of the decorators (the second alternative `function_def_raw` is tried at the original position only when `decorators` does not match, because a position that starts decorators holds `@`, where `def`, `async` and `class` cannot match, so the factoring is PEG ordered choice); `function_def_raw` and the `async def` alternative share one function, which reads `async` when present (the two alternatives start with different tokens); `class_def` the same with `class_with_decorators`. A decorated node keeps the range of the `def`, `async` or `class` token, as CPython does (`_PyPegen_function_def_decorators` copies the position). `function_def` and `class_def` call `descend` once for themselves and once more before the shared function, so one call of the specification (`function_def` to `function_def_raw`) costs the two descents it has. `func_type_comment` calls `descend` and never matches; `function_def_raw` still calls it, as the specification's `opt (ref func_type_comment)` does, and `type_comment` is always `None`. `type_params` is a stub, so no fixture holds `[T]`. A function without `params` gets `empty_arguments` at the token after `(`, as `lambdef` does after `lambda`. Depth, measured in a debug build with a throwaway test that raised the cap to find the deepest accepted input and then ran it on spawned threads: `MAX_DEPTH` is unchanged. Nested `def`, `async def`, `class` (with and without bases) and decorated `def` accept 99 levels (the lexer's limit) and need under 768 KiB; the same with a body of 12 nested parentheses at 90 levels is the deepest accepted (13 is refused); a default, annotation, return annotation, keyword-only default, decorator, class base or class keyword holding parentheses accepts 38 levels, nested calls in a decorator or class base 45, `lambda:` chains in a default 386 and `lambda x=` chains 110; the deepest of them needs between 977 and 984 KiB of debug stack, so the peak stays under 1024 KiB. Pinned by `deepest_accepted_definition_chains_fit_a_default_thread` in `parser.rs`, and `tests/definition_rules.rs` holds the shape tests and the timing tests (40 nested failing definitions, with and without decorators, each under 2 s). Lean groundwork: the `Node` constructors `functionDef`, `asyncFunctionDef` and `classDef` (identifier span, arguments or bases and keywords, body, decorators, returns, type parameters, span), their `meaning` arms in `Bridge.lean` (everything is checked except `type_comment`, which is always `None`; the name is the span of the `Name` token, as in `exceptHandler`), `Rule.written` arms, the actions `functionDefRawAction`, `classDefRawAction` and `decoratedDefinitionAction` (which copies the raw node with the decorators), the ranks 45 (`function_def_raw`, `class_def_raw`) and 30 (`func_type_comment`) in `Step.lean`. The proofs of the rules are Batch 57.
- Batch 57 (proofs of the definition rules): `parse_function_def_spec`, `parse_function_def_raw_spec`, `parse_class_def_spec` and `parse_class_def_raw_spec` are `StmtSpec`, `parse_func_type_comment_spec` is `RuleSpec`; all five are fields of `AllSpec` and left `pending_proofs.txt` (42 names, as many as `pending_functions.txt`). `StubsAgree` lost `function_def` and `class_def` and has 2 fields, `type_params` and `match_stmt`; `compound_stmt` now reads `function_def` and `class_def` from the induction. The `type_params` stub is the only callee of the five that is still a stub, so `def f[T]()` and `class C[T]:` stay unreachable from a file, and every other statement of Python but `match` now parses (the 42 stubs are `match_stmt`, the pattern rules and the type parameter rules). 20 new files `Definition*.lean` in `lean/Proofs/Parser` (2787 lines, none over 260). The Rust splits the shared part of `function_def` into `function_with_decorators`, `function_parameters` and `function_tail` because the proof of one function for the whole of it exceeded the heartbeat limit, which `set_option` cannot raise here; each piece has its own lemma, and the decorated variants take their callees at `c + 2 = b` (the `descend` of the rule plus the one before the shared function), the raw and decorators ones at `c + 1 = b`. `make translate` gives the mutual blocks 270 and 51 `partial_fixpoint` definitions (11065 and 2089 lines; the second grew from 41 and 1661), 379 in `Funs.lean` (27743 lines, `Types.lean` 1415), no external function and no `axiom`. Fixtures: `resources/ast/definition` (23 files) and `resources/ast/program` (5 realistic programs: every parameter kind, decorators, nested definitions, classes with bases, a keyword and methods, `async def` with `await`, `async for`, `async with`, `yield`, `yield from`, `try`, `with`, comprehensions, `lambda`). Depth: unchanged from Batch 56, nested `def` and `class` accept 99 levels in under 768 KiB, a definition inside an expression-bearing statement 38, the peak stays under 984 KiB. Known gaps added: `Means` checks the identifier of a definition as the span of its `Name` token, not its text, and not `type_comment`.
- Batch 58 (the type parameter rules, Rust and groundwork; the proofs are the next batch): the six rules are written in full in `parser/type_param.rs` (58 lines before, 157 now) and `type_params` and `type_param_seq` return `Step<Vec<NodeId>>` (`RuleValue::Nodes`, the dispatcher is regenerated). `type_param` is a plain descending rule with three alternatives, `type_var` (`NAME [bound] [default]`), `type_var_tuple` (`'*' NAME [starred default]`) and `param_spec` (`'**' NAME [default]`), each a function of its own that reads its optional parts with an inline `match` on the callee's `Option<Hit>` (the `raise_cause` shape), so the three alternatives are tried in grammar order and exclude one another by their first tokens. `type_param` has no `Memoized` entry although `python.gram` marks it `(memo)`: the specification has no memo, and a memoised rule only adds entries that `MemoCorrect` already constrains (as for `arguments`); a parameter list is parsed once per `def`, `class` or `type` that holds it, so the memo would save nothing. `type_param_seq` is `type_param` then `repeat_separated` with the new variant `Separated::CommaTypeParam` and `optional` for the trailing comma, the shape of `import_from_as_names`. A node is `TypeParam::TypeVar`, `TypeVarTuple` or `ParamSpec` with the `TextRange` of its `NAME` and the `bound` and `default_value` node ids, the node ranging from the name (or the `*` or `**`) to the end of the last part. Fixtures: 60 under `resources/ast/type_param` (every alternative of each rule, each caller `def`, `async def`, `class`, `type`, bounds, defaults, `*Ts = *tuple[int, str]`, `*Ts = *a, *b` (a default then a second parameter), `**P = ...`, trailing commas, soft-keyword names, lambdas in bounds) and 49 under `resources/reject/type_param`, all matched against `ast.parse`; `tests/type_param_rules.rs` checks node ranges and `RuleMatch.end` through `parse_rule`, the sequence's trailing comma and a long list, and refuses 400-parameter lists and 40 nested classes and `def`s holding type parameters in under 2 s. `tests/simple_rules.rs` now expects `type X[T] = int` to parse with one parameter, and `tests/dispatch.rs` uses `patterns` as its stub. Fourteen whole stdlib files that hold type parameters (`test_type_params.py`, `test_type_aliases.py`, `test_funcattrs.py`, `typinganndata/ann_module695.py`, `test_typing.py`, `test_functools.py`, `test_builtin.py` and seven more) give the same tree as `ast.parse`; `typing.py` and `_pyrepl/utils.py` are refused only for the `match` statements they hold (a stub). Depth: the new rules join no cycle of their own (`type_param` reaches `expression`, which never reaches a type parameter list), so `MAX_DEPTH` is unchanged. A bound, a default, a starred default or the value of a `type` statement holding parentheses accepts 38 levels (the figure of every other expression slot), nested calls 45, `lambda:` 386 and brackets 36; the deepest of them needs at most 970 KiB of debug stack on a spawned thread (`def f[T: f(f(...))]`), 900 KiB for the parenthesised bound, under the 1024 KiB half of a 2 MiB thread (`deepest_accepted_type_parameter_chains_fit_a_default_thread` pins the counts). `make translate`: the first `mutual` block grows from 270 to 279 `partial_fixpoint` definitions (11065 to 11430 lines, the second block stays at 51 and 2090), 388 in `Funs.lean` (28042 lines, `Types.lean` 1417), no external function and no `axiom`. The nine functions join the first block because `separated_item` reaches `parse_type_param` and `repeat_separated` is called from the expression rules. Lean groundwork: `Rule.written` arms, the `Node` constructors `typeVar`, `typeVarTuple` and `paramSpec` (identifier span, optional bound and default, span) and the actions `typeParamsAction`, `typeParamAction` and `typeParamDefaultAction` in `Actions.lean` (`type_param_seq` reuses `starNamedExpressionsAction`, which reads the same `gather, opt` tree), the three `meaning` arms in `Bridge.lean` (`Means` checks the name span, the bound and the default of each kind), the ranks 23 (`type_params`), 22 (`type_param_seq`) and 21 (`type_param` and the three single-part rules) in `Step.lean`, totality: the six rules are fields of `AllD` and `Returns` (`TotalBase.lean`, `Total.lean`) with `<rule>_total` in `TotalB.lean`, and `type_var`, `type_var_tuple` and `param_spec` have their lemmas in the new `TypeParamTotal.lean`; `parse_type_params_total` left `Helpers.lean`; `DefinitionTotal.lean`'s `function_with_decorators_total` now takes `AllD` from `allD` as `class_with_decorators_total` does. Nine more members of the first block pushed five `auto_sz` proofs in `LambdaTotal.lean` over Lean's default `maxRecDepth` (512; the failing step was the `refine`-then-`close_sz` alternative of `auto_sz`, which raises the limit instead of failing, so `first` does not catch it), so `lean/lakefile.lean` now gives the `Proofs` library `maxRecDepth 1024` as a `leanOption`; no `set_option` appears in `lean/Proofs`. `meaning` now answers for `TypeParam` nodes, so the two proofs that split `meaning` by node kind (`means_other` in `StringJoined.lean` and the one in `TstringConcat.lean`) gained a `TypeParam` arm. The tree was red until the proofs of Batch 59 landed.
- Batch 59 (proofs of the type parameter rules): `parse_type_params_spec` and `parse_type_param_seq_spec` are `ListSpec`, `parse_type_param_spec`, `parse_type_param_bound_spec`, `parse_type_param_default_spec` and `parse_type_param_starred_default_spec` are `RuleSpec`; all six are fields of `AllSpec` (163 fields, one per written rule), in `theorems.txt` and off `pending_proofs.txt` (36 names, as many as `pending_functions.txt`); `#print axioms` on each lists `propext`, `Classical.choice` and `Quot.sound`. `StubsAgree` lost `type_params` and has 1 field, `match_stmt`; `type_alias`, `function_def`, `function_def_raw`, `class_def` and `class_def_raw` read `type_params` from the induction now, so `def f[T]()`, `class C[T]:` and `type X[T] = int` are reached by the proofs and by `make ast`. Ten files `TypeParam*.lean` in `lean/Proofs/Parser` (1268 lines, none over 200): `TypeParamTokens` (`bound`, `default`, `starred_default`: a token then `expression` or `star_expression`), `TypeParamSeq` (`type_param_seq`, the gather `','.type_param+ [',']`, `ListSpec`), `TypeParamTotal`, `TypeParamCall` (`optCall`, the Lean definition of one optional callee call followed by a continuation, with `optCall_spec`, which turns the callee's `RuleSpec` into the cases error, no match and match for the continuation, and the three `Means` lemmas of the node kinds), `TypeParamFinish` (`tp_finish`: `finish` of a node whose action is `nvf (Spec.extra ..)`, shared by the three alternatives), `TypeParamVar`, `TypeParamTuple` and `TypeParamSpec` (one alternative each, the last two generated from one template; each has `<alt>_eq` against the Rust by `rfl`, a `_leaf` lemma for `node_range` then `finish` and the `AltSpec`), `TypeParamList` (`type_params`, `'[' type_param_seq ']'`, the shape of `import_from_targets`'s parenthesised alternative) and `TypeParamRule` (`type_param`, an `orElse` chain of the three alternatives through `orElse_spec` and `last_spec`). Every module builds in under 5 s. The alternatives of `invalid_type_param` are dropped by the generated body, as for every `invalid_*`. `make verify` warm: 88 s wall (184 s user). Known gaps added: `Means` checks the name of a type parameter as the span of its `NAME` token, not its text. `lean/lakefile.lean` gives the `Proofs` library `maxRecDepth 1024` (Batch 58): a `leanOption` of the library, not a `set_option` in a file, since the nine members the first mutual block gained pushed five `auto_sz` proofs of `LambdaTotal.lean` over Lean's default of 512.
- Batch 62 (the literal pattern rules, Rust and groundwork; the proofs are Batch 63): the seven rules are written in full in `parser/pattern.rs`, none memoised or left-recursive and all `Step<NodeId>`. `literal_pattern` and `literal_expr` try `signed_number_alone` (`signed_number` not followed by `+` or `-`), `complex_number`, then `strings` (guarded for `literal_expr` by `literal_strings`, a `String`, `FstringStart` or `TstringStart` token) and the `None`, `True`, `False` tokens (`match_singleton` builds `MatchSingleton` with a `Literal` over the token, `constant_singleton` a `Constant`); `match_value` wraps a hit in `MatchValue`. `complex_number` is two `complex` alternatives, one per sign (`Complex::Add`, `Subtract`), each `signed_real_number`, the sign token, `imaginary_number`. `signed_number` is `NUMBER` (`add_number`) or `negated_number` (`-` `NUMBER`, a `UnaryOp` `USub` over the number through `negate`); `signed_real_number` is `real_number` or `-` `real_number`; `real_number` and `imaginary_number` read one `NUMBER`. `_PyPegen_ensure_real` and `_PyPegen_ensure_imaginary` are not made (Known differences). No new cycle: nothing calls these rules back, so `MAX_DEPTH` is unchanged and the rules add at most four `descend` levels (`literal_pattern`, `complex_number`, `signed_real_number`, `real_number`). Lean groundwork: `Node.matchValue` and `Node.matchSingleton`, the actions `literalPatternAction`, `literalExprAction`, `signedNumberAction`, `signedRealNumberAction`, `numberAction` (`complex_number` is `binaryRule sp [.Add, .Sub]`), their `meaning` arms in `Bridge.lean`, the `Rule.written` arms, the ranks 24 (`literal_pattern`, `literal_expr`), 12, 11 and 10 in `Step.lean`, the seven fields of `AllD` and their `_of` and `_total` lemmas, and the helper lemmas of `LiteralPatternTotal.lean`. The whole-file fixtures under `resources/ast/literal_pattern` are `match x:` programs that parse once `match_stmt` is written.
- Batches 68 and 69 (the mapping and class pattern rules `mapping_pattern`, `items_pattern`, `key_value_pattern`, `double_star_pattern`, `class_pattern`, `positional_patterns`, `keyword_patterns` and `keyword_pattern`, Rust and proofs): the last stubs. All in `parser/pattern.rs` (1355 lines, about 470 net added) with `tests/mapping_pattern_rules.rs` (373 lines). `items_pattern` and `keyword_patterns` return the `Pairs` value (the `Pair`/`Pairs` of the dict rules are reused: a key and a value, or a keyword range and a pattern) through the gather `gather_pairs` with the loop `repeat_pair_item` over `display::PairSequence` and the enum `PairItem` (`KeyValue`, `Keyword`); `key_value_pattern` and `keyword_pattern` return a `Pair`, `positional_patterns` a `Vec<NodeId>`. `mapping_pattern`'s four alternatives are helpers of one function each and re-parse `'{' items_pattern` in the third and fourth (cheap: every nested `pattern` goes through the memoised `closed_pattern`); `class_pattern` calls `class_head` (`name_or_attr '('`) in each of its four alternatives (cheap: `attr` is memoised), builds the node with `class_node` and reads the keyword names with `keyword_ranges`. Lean: `Node.matchMapping` and `Node.matchClass`, `mappingPatternAction` takes `toks` because the name of `**rest` is the span of the token at the index (the `MatchAs`-style rule), and the keyword key names are proved to be names on the specification side (`kwps_keys`, `PatKeywordNames.lean`). Hand-written Lean: groundwork about 500 lines, eight step-lemma files about 1526 lines (`DoubleStarPattern`, `KeyValuePattern`, `KeywordPattern*`, `PositionalPatterns*`, `PatPair*`), the mapping rule 1413 and the class rule 835 lines; `StubsNoMatch.lean` deleted. `AllSpec` has 199 fields, the eight `parse_<rule>_spec` are in `theorems.txt` and both pending lists are empty. Generated Lean: `Funs.lean` 30870 lines, `Types.lean` 1452, the first `mutual` block 322 `partial_fixpoint` members and the second 55; `make translate` needed `-max-heartbeats 3000000`. Fixtures: 76 under `resources/ast/mapping_pattern` and 74 under `resources/reject/mapping_pattern`. Depth (debug, spawned 2 MiB thread, peak stack): `{1: ...` 111 levels at most 713 KiB; `C(...` 130 at most 698; `C(y, a=...` 111 at most 743 (the worst); `{1: C(a=...)}` 55 at most 713; `{1: [C(a=(...))]}` 30 at most 668; `((C(...)))` 48 at most 638; `MAX_DEPTH` stays 800. Time: eight shapes with the failure innermost, each at 20, 40, 80 and 105 levels, all linear (the whole test takes 0.03 s). Known differences, left to the check pass of Batch 72 because `ast.parse` accepts what `compile` refuses: duplicate mapping keys (`{1: x, 1: y}`, repeated strings, repeated `None`: "mapping pattern checks duplicate key"; `{a.b: x, a.b: y}` compiles), repeated class keyword names (`C(a=x, a=y)`: "attribute name repeated in class pattern"), and a non-literal key such as `{f"a": x}`. `C(a=x, y)` and `{**r, 1: x}` are grammar refusals made here too, so no difference. Stdlib: over the 1870 files of python3.14's standard library, 1863 give the same tree as `ast.parse` (26 of them hold a `match` statement), 4 are refused by CPython too and 3 are refused by design (`test/encoded_modules/module_iso_8859_1.py`, `module_koi8_r.py` and `test/tokenizedata/coding20731.py`, encodings other than UTF-8); no file differs.
- Batch 60 (the match rules `match_stmt`, `subject_expr`, `case_block`, `guard`, `patterns`, `pattern`, `as_pattern`, `or_pattern` and `closed_pattern`, Rust and groundwork; the proofs are Batch 61): all in `parser/pattern.rs`, each `Step<NodeId>`. `compound_stmt` already ended with `parse_match_stmt` and tries it last, so `match = 1`, `match(x)`, `match[x]`, `match * a`, `match: int = 1`, `match.x` and `match -1` fall through to the simple statements (fixtures `resources/ast/match/match_stmt__6` to `__8` and `__10`). `match_stmt` is the soft keyword `match` (`at_soft_keyword`), `subject_expr`, `:`, `Newline`, `Indent`, the loop `repeat_case_block` (a `Sequence`, one `case_block` a round, continuing only while the end moves right), at least one case and `Dedent`; the node is `finish_solid` over `pos..cases.end + 1`, so it ends at the last solid token as `if_stmt` does. `subject_expr` is `subject_tuple` (`star_named_expression` `,` `star_named_expressions?`, a `Tuple` in `Load` built with `seq_insert_in_front`) and then `named_expression`. `case_block` is the soft keyword `case`, `patterns`, an optional `guard`, `:` and `parse_block`; its `MatchCase` node (no ASDL position, but a range) is `finish_solid` over the whole block. `guard` returns the expression after `if`. `patterns` tries `open_sequence_pattern` (a stub, now `Step<Vec<NodeId>>`, so `patterns` wraps its list in a `MatchSequence`) and then `pattern`; `pattern` is `as_pattern` then `or_pattern`; `as_pattern` is `or_pattern` `as` `pattern_capture_target` (a stub) and the name of its `MatchAs` is the range of the target's last token; `or_pattern` is `closed_pattern` and the gather (`repeat_separated` with the new `Separated::VbarClosedPattern`), and returns its first hit itself when no `|` follows, else a `MatchOr`. `closed_pattern` is memoised (`Memoized::ClosedPattern`, `MemoRow.closed_pattern`; `closed_pattern_raw` tries `literal_pattern` and the seven stubs `capture_pattern`, `wildcard_pattern`, `value_pattern`, `group_pattern`, `sequence_pattern`, `mapping_pattern` and `class_pattern` in grammar order), so the three parses of one `or_pattern` at a position (`open_sequence_pattern`, `as_pattern`, `or_pattern`) read each `closed_pattern` from the memo: a failed `as` costs one more pass over the gather, never an exponential one. Linear time is pinned by `tests/match_rules.rs`: 40 and 49 nested failing `match` blocks (four shapes of `case`), `match(` around 37 calls or 36 parentheses, 20000 alternatives `1 | 1 | ...` followed by a failing `as`, guard or body, and 5000 cases. Fixtures: 43 under `resources/ast/match` and 41 under `resources/reject/match`; `make ast ONLY=match` and `ONLY=literal_pattern` match `ast.parse`. A whole-file fixture cannot hold what needs a stub: every pattern that is not a literal or an `|` of literals, so `case 1, 2:` (`open_sequence_pattern`), `case x:`, `case _:`, `case a.b:`, `case (1):`, `case [1]:`, `case {1: 2}:`, `case C():` and `case 1 as x:`. Over the 1870 files of python3.14's standard library, 1840 match `ast.parse` (3 of them hold a `match` statement), 4 are refused by CPython too, 3 are refused by design (encodings) and 23 files with `match` statements are refused, each because a case holds a pattern of the stub list. Depth: `match_stmt` joins the cycle through `block`, `statements` and `compound_stmt`, and `subject_expr` is a new door into the expression cycles. Smallest stack that does not overflow at 800, in KiB, with the deepest accepted level on a spawned debug thread: 49 nested `match` blocks (the indentation limit, two levels of indentation a match) 289; a subject `match ((...x...)):` 38 levels 865, `f(` 45 levels 961, `*f(...),` 46 levels 977 (the worst, 1071 KiB free), `[` 36 levels 817, `x | (` 38 levels 881, `x < (` 35 levels 865, `f(a=` 38 levels 945; parentheses inside 49 nested matches 24 levels 801 and calls 29 levels 881, inside 10 matches 36 levels 849 and 42 levels 929. All are within the 1024 KiB half of a 2 MiB thread, so `MAX_DEPTH`, the 38 parentheses and the 99 indentation levels are unchanged; `deepest_accepted_match_chains_fit_a_default_thread` pins them. Lean groundwork: `Node.matchStmt`, `matchCase`, `matchSequence`, `matchAs` (a pattern and the name's span) and `matchOr`; the actions `matchStmtAction`, `subjectExprAction`, `caseBlockAction`, `guardAction`, `patternsAction`, `patternAction` (also `closed_pattern`), `asPatternAction` and `orPatternAction`; their `meaning` arms in `Bridge.lean`; the `Rule.written` and `spineAction` arms; `ClosedPattern` in `memoAt`, `row_put_spec` and `specRule`; ranks 44 (`subject_expr`), 45 (`case_block`), 21 (`guard`), 32 to 26 for `patterns`, `open_sequence_pattern`, `pattern`, `as_pattern`, `or_pattern`, `closed_pattern` and 25 or 24 for the seven stubs; totality: seven fields of `AllD` (`subject_expr`, `guard`, `patterns`, `pattern`, `as_pattern`, `or_pattern`, `closed_pattern`, proved in `TotalB.lean`) and two of `AllD2` (`match_stmt`, `case_block`, `MatchTotal.lean`, with the loop lemmas of `repeat_case_block`, because `case_block` calls `block`), `parse_<stub>_stub_total` for the nine stubs the rules call, `closed_pattern_raw_total` and `subject_tuple_total` in `LiteralPatternTotal.lean`; `at_soft_keyword_spec` now also says a hit is inside the tokens. The nine rules left `pending_functions.txt`. `match_stmt` was still a field of `StubsAgree` after this batch, so `StubsAgree.lean` and what imports it were red until the proofs of Batch 61 and 63 landed: the stubs `capture_pattern`, `wildcard_pattern`, `value_pattern`, `group_pattern`, `sequence_pattern`, `mapping_pattern`, `class_pattern`, `pattern_capture_target` (each a `RuleSpec`) and `open_sequence_pattern` (a `ListSpec`) join `StubsAgree` and `match_stmt` leaves it, with the step lemmas, `AllSpec` and `allSpec`.
- Batches 64 and 65 (the capture pattern rules `attr`, `name_or_attr`, `pattern_capture_target`, `wildcard_pattern`, `capture_pattern`, `value_pattern` and `group_pattern`, Rust and proofs): `attr` is left-recursive (`attr: name_or_attr '.' NAME`) and `name_or_attr: attr | NAME` calls it back at the same position, so `attr` leads the cycle and the rank of the two is swapped from the groundwork: `attr` 23, `name_or_attr` 24 (the generated `Spec.Rule.rank` gives `name_or_attr` 2 unseeded and 0 with the seed of `attr`). Inside one round of `attr`'s growth the call to `name_or_attr` reads the seed, which the unseeded `RuleSpec .name_or_attr` cannot state (`SeedsFit` refuses it), so `AttrBase.lean` defines `SeededSpec`, the statement of a callee run with the leader's seed on the stack, proved for `name_or_attr` by `seeded_name_or_attr_step` (`AttrSeeded.lean`) and consumed by `ref_then_seeded_spec` (`RefThenSeeded.lean`) and `attr_dispatch` (`AttrDispatch.lean`); it is not an `AllSpec` field, the `attr` entry of `allSpec` passes it directly, while `name_or_attr` is an ordinary `RuleSpec` (`NameOrAttrStep.lean`) built on `attr`'s. No existing definition or statement changed. `AllSpec` has 186 fields, the seven `parse_<rule>_spec` are in `theorems.txt` and off `pending_proofs.txt` (13 names, as many as `pending_functions.txt`), `StubsAgree` lost `capture_pattern`, `wildcard_pattern`, `value_pattern`, `group_pattern` and `pattern_capture_target` (4 fields left) and `closed_pattern` and `as_pattern` read them from the induction. `#print axioms` on `parse_attr_spec`, `parse_name_or_attr_spec` and `parse_file_correct` lists `propext`, `Classical.choice` and `Quot.sound`. Size: Rust 152 lines added and 38 removed in `parser.rs` and `parser/pattern.rs`, generated Lean 560 added and 294 removed, hand-written Lean 1510 lines in 16 new files (`AttrBase`, `AttrTail`, `RefThenSeeded`, `AttrDispatch`, `AttrSeeded`, `NameOrAttrStep`, `PatCapture*`, `PatWildcard`, `PatValue`, `PatGroup`) plus the assembly. Depth: a nested group pattern level `((((...` costs about 5 budget units, 156 levels of `x`, `a.b`, `_` or `x as y` and 157 of `1` are accepted at the current `MAX_DEPTH` (800), the deepest accepted input peaks at 512 to 640 KiB of debug stack, and 40 nested groups with a failure innermost are refused in under 0.5 ms.
- Batches 66 and 67 (the sequence pattern rules `sequence_pattern`, `open_sequence_pattern`, `maybe_sequence_pattern`, `maybe_star_pattern` and `star_pattern`, Rust and proofs): all in `parser/pattern.rs`. `star_pattern` is memoised (`Memoized::StarPattern`, a new `MemoRow` field with arms in `empty_row`, `row_get`, `row_put` and `memo_dispatch`, and `specRule` and `memoAt` on the Lean side): as `python.gram` marks it (`star_pattern (memo)`). `open_sequence_pattern` and `maybe_sequence_pattern` return `Step<Vec<NodeId>>` (`seq_insert_in_front`, `singleton_seq`, the loop `repeat_maybe_star_pattern`); `sequence_pattern` is `bracket_sequence` then `parenthesized_sequence`, each an optional list callee between two tokens, and a matched list followed by a wrong closing token is `no_match`, as the PEG `opt` says. Ranks: 31 for `open_sequence_pattern` and `maybe_sequence_pattern`, 30 for `maybe_star_pattern`, 24 for `sequence_pattern`, 22 for `star_pattern`. Proofs: `StarPattern.lean` (memoised, over `pattern_capture_target` and `wildcard_pattern`), `MaybeStarPattern.lean`, `MaybeStarLoop.lean` and `MaybeSequencePattern.lean` (a gather over `maybe_star_pattern` with an optional comma, `ListSpec`), `MaybeSeqSolid.lean`, `OpenSequencePattern.lean` (`open_seq_items_spec`, the tuple-items shape with a list callee and the solid end proved in the same pass through `WP.spec_and`; `ListSpec` and `OpenSeqSolid`) and `SequencePattern.lean` (`seq_alt`, one generic alternative over the two tokens and the callee, used twice). `StubsAgree` lost `sequence_pattern` and `open_sequence_pattern` (2 fields left, `mapping_pattern` and `class_pattern`), `OpenSeqAgree` is gone, `closed_pattern` reads `sequence_pattern` and `patterns` reads `open_sequence_pattern` from the induction. `AllSpec` has 191 fields, the five `parse_<rule>_spec` are in `theorems.txt` and off `pending_proofs.txt` (8 names, as many as `pending_functions.txt`). `#print axioms` on `parse_sequence_pattern_spec`, `parse_open_sequence_pattern_spec` and `parse_file_correct` lists `propext`, `Classical.choice` and `Quot.sound`. Size: Rust 199 lines added and 31 removed in `parser.rs`, `parser/dispatch.rs` and `parser/pattern.rs`, generated Lean 518 added and 129 removed, hand-written Lean 1642 lines added and 50 removed (seven new files of 60 to 311 lines, plus the groundwork in `Spec/Actions.lean` and `Spec/Spine.lean`, the totality lemmas and the assembly), 469 lines of tests and fixtures. Depth, a debug build on a spawned 2 MiB thread: `[[[...` nested 111 levels (609 KiB), `[*a, [*a, ...` 111 (657 KiB), `(x,), (x,), ...` 156 (593 KiB), `[(x,),` 65 (609 KiB), `([x],)` 65 (609 KiB) and a plain group `(x)` 156 (593 KiB), within the 1024 KiB half, so `MAX_DEPTH` stays 800. Time: `case [[[...x` with a failure innermost refuses 40 levels in 109 us and 80 levels in 193 us, linear in the depth.
- Batch 61 and 63 (proofs of the match and literal pattern rules): `parse_real_number_spec`, `parse_imaginary_number_spec`, `parse_signed_number_spec`, `parse_signed_real_number_spec`, `parse_complex_number_spec`, `parse_literal_pattern_spec`, `parse_literal_expr_spec`, `parse_guard_spec`, `parse_subject_expr_spec`, `parse_closed_pattern_spec`, `parse_pattern_spec`, `parse_as_pattern_spec`, `parse_or_pattern_spec` and `parse_patterns_spec` are `RuleSpec`, `parse_case_block_spec` and `parse_match_stmt_spec` are `StmtSpec` (the match statement ends after a `Dedent`, as `compound_stmt` already expected); all sixteen are fields of `AllSpec` (179 fields, one per written rule), in `theorems.txt` and off `pending_proofs.txt` (20 names, as many as `pending_functions.txt`); `#print axioms` on each lists `propext`, `Classical.choice` and `Quot.sound`. `StubsAgree` lost `match_stmt` and has 9 fields, the stubs the new rules call: `capture_pattern`, `wildcard_pattern`, `value_pattern`, `group_pattern`, `sequence_pattern`, `mapping_pattern`, `class_pattern` and `pattern_capture_target` (each `RuleSpec`, proved in `stubsAgree_noMatch` by `stub_rule_spec`) and `open_sequence_pattern : ∀ b, OpenSeqAgree st toks src b` (proved by `open_sequence_pattern_stub_agree`); `compound_stmt` reads `match_stmt` from the induction now. Step lemmas by shape: the number rules and the literal rules are the `Literal*.lean` files, `closed_pattern` is a memoised rule with eight callees (`PatternClosed.lean`), `patterns` takes the stub's two fields and `subject_expr` a `StarSolid` hypothesis that `star_named_solid_step` discharges (as `del_stmt` does for `del_targets`). `case_block` and `match_stmt` are proved after `while_stmt` and `type_alias`: the Rust of each is a function inlined in a `RuleFn` (`caseBody`, `matchBody`) whose tail after the optional or last callee is a Lean definition mirroring the Rust (`caseTailM`, `matchRestM`), so `parse_<rule>_eq` is `rfl`. `MatchCaseBase` (`ev_soft`, the `agree_err_run` and `olc_err_agrees` lifts for a callee's `Agrees`, `soft_next_lt`, `match_case_means`), `MatchCaseTail` (`case_tail`, the `:` and `block` and `finish_solid` of a `MatchCase`), `MatchCase` (`case_alt`, `parse_case_block_step`), `MatchLoop` (`repeat_case_block_loop_step`, the loop of `except_block` with `case_block`), `MatchStmtRest` (`matchRestM`, `match_stmt_means`, `agree_three`: the three tokens `:` `Newline` `Indent` as one lift), `MatchStmtRestSpec` (`match_rest`) and `MatchStmt` (`match_alt`, `parse_match_stmt_step`): 1223 lines in nine `Match*.lean` files, none over 240 and each under 10 s. The whole batch (parts 1 to 5) added 31 Lean files in `lean/Proofs/Parser` (4066 lines) and changed 20 more (909 lines added, 26 removed); `Spec.Examples` gained two checks (`match x:` with one `case 1: pass`, and the refusal of a `match` header with no cases), the first compared by hand with the positions `ast.parse` gives. `make translate`: the first `mutual` block is 282 `partial_fixpoint` definitions (11662 lines) and the second 55 (2326), 395 in `Funs.lean` (29214 lines, `Types.lean` 1435), no external function and no `axiom`. `make verify` warm (with the Lean built): 116 s wall (346 s user); `Spec.Examples` 64 s. Fixtures: 43 under `resources/ast/match` and 41 under `resources/reject/match`, and `resources/ast/literal_pattern`; the 23 standard library files with `match` statements that hold a pattern of the stub list stay refused.
- Batch 25 (proofs of the display rules): `parse_tuple_spec`, `parse_list_spec`, `parse_set_spec`, `parse_slices_spec` and `parse_slice_spec` are fields of `AllSpec`, all `RuleSpec`, and the five left `pending_proofs.txt`; `StubsAgree` lost `tuple`, `list`, `set` and `slices` and gained `starred_expression` (a stub `slices` reaches, rank 43). New files in `lean/Proofs/Parser`: `ListCallee`, `ListRule`, `SeqCombinators`, `TupleItems`, `TupleRule` (a rule that calls a list rule as a callee, `lc_*`), `SliceParts`, `SliceRange`, `SliceRule`, and `SliceLoop`, `SlicesItem`, `SlicesGather`, `SlicesStep`, `ElemAdv`, `SlicesAlt`, `SlicesRule` (the gather over `(slice|starred_expression)`, whose element is a `choice` of two rules, so `GS` and `CollectsS` replace `GStep` and `Collects`), about 3500 lines of hand-written Lean.
- The generated grammar (Task 16.1 of the plan): `tools/gen_lean_grammar.py` is 388 lines and
  writes `lean/Spec/Grammar.lean`, 1624 lines (199 rules), which replaces the 295 hand-written
  lines of the Phase 1 transcription; the hand-written `lean/Spec/Spine.lean` (the 28 written
  rules, `spine`, `spine_body`) is 48 lines and `Peg.lean` gained 8 (`Body.word`, `Body.rule`).
  The other hand-written Lean changed by 138 lines added and 135 removed, nearly all of them
  dropping the type parameter `X` of `Spec.Rule` and `Spec.Stubs`. `Spec.Grammar` builds in
  4.4 s and `lean Spec/Grammar.lean` takes 3.8 s of CPU, against 2.2 s for the hand version;
  `make verify` warm stays at 78 s, cold after a change to `Spec.Peg` 206 s.
- Fuel by nesting depth and seeds shared with nested calls (Part B1 of Batch 16): `Peg.lean`
  228 lines (+10: `Seeds`, `Grammar.leader`, `Grammar.keep`, `run` with a seed list),
  `PegLemmas.lean` 598 (+47: `run_succ`, `run_keep`, `run_drop`, `keep_nil`, `SeedFits` over a
  list), `Grammar.lean` 1825 (+201, `Rule.leader`), `gen_lean_grammar.py` 400 (+12), the parser
  proofs 86 lines added and 72 removed (no theorem statement and none of `Agrees`,
  `SpecAns`, `RuleSpec`, `RulePost`, `MemoCorrect`, `SeedOk` changed; `LoopAns` in `Grow.lean`
  now bounds the rounds by the token count), `Examples.lean` +75 (a flat file of 50 `pass` and a
  flat sum of 30 operands at fuel 40, `attr` and `name_or_attr` on the whole generated grammar).
  No Rust changed: `grow` and `repeat_separated` never spend budget per round or per item.
  `Spec.Examples` builds in about 30 s alone, 52 s inside `make verify`, against 9.4 s before:
  the new examples are long and the kernel evaluates the specification without a memo.
  `make verify` warm: 51 s.
- The fuel bound (Part B2 of Batch 16): `lean/Proofs/Grammar.lean` 663 hand-written lines
  (`mayStay`, `leftCalls`, `RankStep`, the `_adv` and `_some` lemmas, `run_some`, the three
  theorems); `Grammar.lean` 2230 generated (+405: `Rule.all`, `Rule.count`, `Rule.rank`);
  `gen_lean_grammar.py` 485 (+85); `Actions.lean` +10 and `Examples.lean` -6 (`pegenStubs` moved,
  `pythonGrammar`, `fuelBound`). No Rust changed. `lean Proofs/Grammar.lean` takes 6.4 s of CPU,
  most of it `rule_ranks` by `decide +kernel`. `make verify` after the change to `Spec.Grammar`:
  268 s; warm: 72 s.
- Translation of the parser (Task 2.2 of the plan): every function translates, with no external
  function and no `axiom`. The recursive functions form one `mutual` block in `Funs.lean` of 71
  `partial_fixpoint` definitions and 2703 lines (84 `partial_fixpoint` in the file), which
  `lake build` checks in 9.8 s cold. A loop whose body calls its own enclosing recursion
  (`repeat_separated_loop`, which calls `separated_item` and through it the rules) translates as
  a member of that block. No construct had to change for Aeneas after it was written; the parser
  was written inside the known limits from the start (`vec!` has no model, so `singleton_seq`
  pushes into `Vec::new()`), and neither fallback of Task 2.2 was needed.
- Changes the Rust needed for the tokenizer: the three listed in Status above (a variable renamed
  from `lexer` to `state`, `is_digit` without `u8::is_ascii_digit`, the `levels` count instead of
  `Vec::pop`), all forced by the toolchain. The parser proofs needed no change to the Rust.
- Agent effort, in tool calls from the agents' reports. Batch 2: the parser, its translation, the
  stack bound and the end-marker fix 83; the specification with two review fixes 67; the proofs,
  three agents, 317; reviews about 165; about 632 in all. Batch 3 (tokenizer operators and
  keywords): 45, and 30 for reviews. Batch 4 (numbers): about 40.
- Batch 4 added `lexer/number.rs` (200 lines with no test), `lean/Proofs/Number.lean` (391 lines)
  and changed 19 lines of `Tokenize.lean`; the old `scan_digits` and its two lemmas went. The
  scanner is plain functions from a position to `Result<usize, LexError>`, each loop in its own
  function, so every lemma states only that a returned end lies between its start and
  `source.len()`. No theorem statement changed and the token count bound is unchanged: a number
  is one token of at least one byte. `make verify` warm: 20 s.
- Batch 5 (names outside ASCII) added `lexer/name.rs` (145 lines with no test), the generated
  `lexer/xid.rs` (1567 lines: 685 `XID_Start` and 800 `XID_Continue` ranges in 15 constants), 1022
  lines of generated Lean, `lean/Proofs/Name.lean` (300 lines), and changed 19 lines of
  `Tokenize.lean`; `scan_name` and its two lemmas moved from `cursor.rs` and `Cursor.lean`. No
  theorem statement changed and the token count bound is unchanged: a name is still one token of
  at least one byte. The Rust changed for the toolchain three times: one table constant of 685
  ranges did not elaborate in Lean, so the tables are split; a `const` array of slices of the
  chunks is a nested borrow, which Aeneas refuses, so the chunk is chosen by a function; and a
  `match` on code point ranges translates to an `if` tree that repeats every later arm in every
  `else`, so the chooser is an `if` chain. `make verify` warm: 25 to 28 s, nearly all of it
  `make translate`.
- Batch 6 (string and bytes literals) added `lexer/string.rs` (140 lines, no test), 354 more
  lines of generated Lean, `lean/Proofs/String.lean` (279 lines), and 23 lines of
  `Tokenize.lean`: `lex_token` scans the prefix first and lexes a string when a quote follows.
  The scanner has the shape of the number scanner, functions from a position to
  `Result<usize, LexError>` with one loop each, so every lemma states only that a returned end
  lies after its start and inside the source; the triple-quoted loop also needs the quote byte to
  be non-zero, so that `byte_at` reading a quote proves the closing quotes are inside the source.
  No theorem statement changed and the token count bound is unchanged: a string is one token of
  at least two bytes. No Rust changed for the toolchain. `make verify` warm: 38 s.
- Batch 7 (f-strings and t-strings) added `lexer/interpolated_string.rs` (365 lines, no test), 913
  more lines of generated Lean, `lean/Proofs/InterpolatedString.lean` (414 lines) and 325 net
  lines of `Tokenize.lean`, and removed 12 lines of `Operator.lean` (`:` and `!` left `operator`).
  `Inv` gained one conjunct, `Quoted`: every saved string context has a non-zero quote byte, so a
  closing `'''` read with `byte_at` lies inside the source. `save_context` and `replace_top` keep
  it, and the context `lex_text`, `lex_colon` and `close_field` work on comes from `top`, a member
  of the stack. The text scanner is one loop over `(pos, named)` with `source.len() - pos` as the
  measure. No theorem statement changed and the token count bound is unchanged: every new token
  is at least one byte. No Rust changed for the proofs. `make verify` warm: 54 s.
- Doubled braces in a format specification (after Batch 7) added the `ResumedSpec` part and a
  `fields` count to `Context`, replacing `base`, and the `TooManyNestedFields` error:
  `interpolated_string.rs` is 389 lines, generated Lean 8847 (`Funs.lean` 8370, `Types.lean`
  477). The proofs changed by 27 added and 13 removed lines: a step lemma for `doubles_braces`,
  the `fields` argument of `with_part`, `open_field` now returning a `Result`, the subtraction in
  `close_field` and the new arm of `lex_string_end`. No theorem statement changed. `make verify`
  warm: 99 s, nearly all of it Charon and Aeneas.
- Batch 8 (line structure in full) added `lexer/indentation.rs` (158 lines with tests), about 460
  net lines of generated Lean (`Funs.lean` 8729, `Types.lean` 495), `lean/Proofs/Indentation.lean`
  (145 lines), and changed `Cursor.lean` (249 added, 43 removed), `Tokenize.lean` (328 added, 243
  removed) and `Spec.lean` (11 added, 2 removed). The specification changed in one place, as the
  batch asked: `GapsAreSpaces` now allows a `GapByte`, a space, tab or form feed, or a byte of a
  backslash continuation that lies inside the gap; the condition is stated over the gap's two
  ends, so a gap is exactly a sequence of blanks and whole continuations. `Prefix` keeps the
  pending gap as `Blank`, which composes across the line start scan and `scan_blanks`. `Book`
  talks about the `tab_to_eight` column. The `Indent` token starts after the last continuation in
  the leading whitespace, so the gap before it is `Blank` up to that point. No theorem statement
  changed and the token count bound is unchanged. No Rust changed for the proofs. `make verify`
  warm: 41 s.
- Batch 9 (source text rules) added `lexer/encoding.rs` (147 lines, no test), 478 net lines of
  generated Lean (`Funs.lean` 9195, `Types.lean` 507), `lean/Proofs/Encoding.lean` (246 lines),
  and changed `Tokenize.lean` (62 added, 9 removed) and `Parser/Entry.lean` (2 added, 1
  removed). `check_text` runs before the main loop and only returns `Ok` or `Err`, so its proof
  is totality alone; `check_declaration` is three scanning loops over one `Run` enum and a search
  loop, each with a measure of the bytes left. The byte order mark is a token so that the gap
  before the first token stays empty: `start_state` returns the state with that token and `pos`
  3, and `Inv` holds there with one token against `2 * 3`. `Spec.lean` and the statements of
  `tokenize_total`, `tokenize_well_formed`, `tokenize_count` and `tokenize_then_parse` did not
  change. No Rust changed for the proofs. `make verify` warm: 39 s.
- Batch 11 specification (Task 11.1) added `lean/Spec/Lexical/`, 502 lines: `Basic.lean` 30,
  `Notation.lean` 60, `SourceCharacter.lean` 36, `Names.lean` 64, `Numbers.lean` 88,
  `Operators.lean` 46, `Examples.lean` 178, which builds in 11 s. No Rust and no proof changed.
  Before the examples, the executable specification was run against the Rust scanners
  (`lex_number`, `lex_name` with `keyword`, `operator`) on 52705 generated inputs, invalid UTF-8
  among them, with no difference.
- Batch 11 proofs, part 1, added `lean/Proofs/Lexical/`, 1643 lines: `Bridge.lean` 68, `Re.lean`
  508, `SourceCharacter.lean` 213, `Keywords.lean` 476, `Operators.lean` 378. No Rust, no
  specification and no earlier proof changed. The keyword and operator tables are compared with
  byte lists once by `decide +kernel` (`keyword_bytes_eq`, `op_bytes_eq`), and each branch of the
  Rust then meets a table filtered by its first byte, which keeps `simp` inside the heartbeat
  limit without `set_option`.
- Batch 11 proofs, part 2 (names), added 1065 lines to `lean/Proofs/Lexical/`: `Decode.lean`
  354, `Xid.lean` 423, `Names.lean` 288. No Rust, no specification and no earlier proof changed.
  The table facts are 16 `decide +kernel` theorems (15 chunks and the `XID_Start` inside
  `XID_Continue` check) and take most of `Xid.lean`'s time. `Xid.lean` names the thresholds of
  the `if` chains in `lexer/xid.rs` once per chunk (`xid_start_chunk_0` to `_6` and
  `xid_continue_chunk_0` to `_7` each rewrite every other chunk to `false`), so when
  `tools/gen_xid.py` moves a threshold those theorems change with it.
  Module times, measured with the machine under load: `Proofs.Lexical.Decode` 5.6 s,
  `Proofs.Lexical.Xid` 20 s, `Proofs.Lexical.Names` 17 to 24 s. The plan's statements for items 2
  to 4 held as written; `scan_name_loop_eq` needs no bound on the position.
- Batch 11 proofs, part 3 (numbers), added 3409 lines to `lean/Proofs/Lexical/`: `ReAlgebra.lean`
  358, `NumberModel.lean` 80, `NumberScan.lean` 1161, `NumberCanon.lean` 347, `NumberPrefix.lean`
  219, `NumberSteps.lean` 290, `NumberFacts.lean` 230, `NumberPaths.lean` 248, `NumberMain.lean`
  208, `NumberWord.lean` 218, `NumberCorrect.lean` 50. No Rust, no specification and no earlier
  proof changed. Every module builds in under 5 s (`NumberScan` 4.6 s). Mathlib's `Language`
  was not used: importing it directly warns about the module system, which `--wfail` rejects, so
  `ReAlgebra.lean` defines its own `Lang` with an `AddCommMonoid` instance and the equivalences
  are closed by `abel`. The plan's statement held, with the hypothesis
  `starts_number source start = ok true` turned into the first bytes inside the proof
  (`starts_number_word`). The model was checked against the specification by evaluation on every
  word of up to 4 bytes over `01789_.eE+jxbolsifrnaX` before the proof (58310 words, no
  difference).
- Batch 12 specification (Task 12.1) added to `lean/Spec/Lexical/` `Strings.lean` 97,
  `FStrings.lean` 215 and `StringExamples.lean` 272 lines, and `Re.live` and `Re.scanned` (12
  lines) to `Notation.lean`. `Strings` and `FStrings` build in about 2.5 s each,
  `StringExamples` in 32 s. No Rust and no proof changed. Before the examples, the `line`
  harness was run against the Rust tokenizer on 34014 generated inputs (prefixes, quotes, nested
  fields and specifications, escapes, line ends, invalid UTF-8, the three limits); the only
  differences came from what the harness leaves out, line ends and backslash joins in code and
  the Rust's UTF-8 check of the whole source before the first token.
- Batch 12 proofs, part (a) (plain strings), added 2079 lines to `lean/Proofs/Lexical/`:
  `StringRe.lean` 265, `StringBody.lean` 235, `StringRes.lean` 317, `StringScan.lean` 328,
  `StringTriple.lean` 195, `StringPrefix.lean` 299, `StringKind.lean` 305, `StringLex.lean` 135.
  No Rust, no specification and no earlier proof changed. Every module builds in under 5 s
  except `StringRe` (16 s, cold). The plan's statement held and was strengthened: no
  hypothesis on `interpolation prefix` and no size hypothesis.
- Batch 12 proofs, part (b) (the middle scanner), added 1491 lines to `lean/Proofs/Lexical/`:
  `MiddleText.lean` 295, `MiddleCases.lean` 173, `MiddleModel.lean` 422, `MiddleLex.lean` 170,
  `MiddleStep.lean` 216, `MiddleLoop.lean` 215. No Rust, no specification and no earlier proof
  changed. Every module builds in under 7 s except `MiddleText` (15 s). The hard part was that
  the two sides step differently: the Rust reads a whole UTF-8 character, a `\r\n` or a
  backslash with the character after it at once, `middle_length` one alternative at a time, and
  only checks UTF-8 after the whole text, so each Rust step is shown to equal several steps of
  the specification with the same `named` flag, and `not_utf8` is carried along (`Clean`).
- Batch 12 proofs, part (c1) (the context stack), added 1603 lines to `lean/Proofs/Lexical/`:
  `StackMap.lean` 287, `StackOps.lean` 272, `StackSteps.lean` 301, `StackFields.lean` 147,
  `StackText.lean` 233, `StackEnd.lean` 179, `StackStart.lean` 184. No Rust, no specification and
  no earlier proof changed. Each module builds in under 25 s. The map is built from the top
  context down, with the brackets cut at `depth` (`build`), so pushing or popping a bracket and
  replacing, pushing or dropping the top context each change one end of the list. Traps: in
  this import set `branch` arrives as `r = unbranch cf` (`cases cf`); `scalar_tac` loops when two
  hypotheses rewrite into each other (`l = levels - 1` and `levels = l + 1`); `step` already
  closes the trivial parts of a post such as `Emitted`.
- Batch 12 proofs, part (c1), second commit (the f-string start without an assumed match length),
  added 378 lines to `lean/Proofs/Lexical/`: `StringStart.lean` 267, `StackQuoted.lean` 111, and
  changed `StackStart.lean` (184 to 191 lines): its hypothesis on the `FSTRING_START` match length
  became the hypothesis that the prefix rule accepts the prefix, which `lex_quoted_stack` derives
  from `string.interpolation`. No Rust, no specification and no other proof changed. Each new
  module builds in under 10 s. The core step: a prefix accepted by `fstringprefix` or
  `tstringprefix` is made of distinct prefix letters, and a quote is not a prefix letter, so
  `string_prefix` of the input is exactly that prefix (`string_prefix_letters`); the dispatch
  uses the `words 5` table and `decide +kernel`, as `prefix_kind` does.
- Batch 12 proofs, part (c2) (the f-string text and operator dispatch), added 680 lines to
  `lean/Proofs/Lexical/`: `StackLexText.lean` 137, `StackOperator.lean` 168, `StackDispatch.lean`
  121, `StackLexOperator.lean` 254. No Rust, no specification and no earlier proof changed.
  Each module builds in under 3 s. Traps: `step` on `with_equal` splits its pair into two names
  (`as ⟨kind, width, h1, h2⟩`) and leaves the overflow of `pos + width` as a goal unless a bound
  on `width` is in context; `Slice.index_usize` gives `source[pos]`, not `source[pos]!`
  (`getElem!_pos`); `operators_in`'s match on a kind that is a variable splits into one case per
  constructor of its patterns, closed through `bracketFirst`.
- Batch 13 specification (Task 13.1) added to `lean/Spec/Lexical/` `LineStructure.lean` 116,
  `Encoding.lean` 67, `Tokens.lean` 92 and `TokenExamples.lean` 196 lines. The first three
  elaborate in about 2 s each, `TokenExamples` in about 24 s. No Rust and no proof changed.
  Before the examples, `tokens` was run against the Rust `tokenize` on 31222 generated inputs,
  with no difference: indented programs with tabs, spaces, form feeds and joinings in their
  leading whitespace, blank and comment lines, brackets, strings and f-string fields across lines,
  every kind of end of input, byte order marks, encoding declarations, NUL and bytes that are not
  UTF-8, 97 to 101 indentation levels, 199 to 201 brackets, and random strings of gap bytes.
- Batch 13 proofs, part (a) (the source checks and the start state), added 1409 lines to
  `lean/Proofs/Lexical/`: `LineMap.lean` 75, `SourceText.lean` 145, `DeclarationLists.lean` 280,
  `DeclarationScan.lean` 138, `DeclarationLoop.lean` 192, `DeclarationName.lean` 222,
  `DeclarationCheck.lean` 242, `StartState.lean` 115. No Rust, no specification and no earlier
  proof changed. Each module builds in under 20 s. Traps: `decide` on `∀ x < 256, …` about
  `lower` hits the recursion limit, so `low_letter` proves the case fold by hand; a theorem whose
  conclusion restates a specification `match` gets its own matcher, and `apply` then unfolds both
  matchers until the heartbeat limit, so the shared answer is a definition (`nameCheck`) and
  `declaration_at` is unfolded one case at a time (`hda_some`, `hda_none`); a branch result
  arrives as `r = unbranch cf`, which `cf_of_ok` and `cf_of_err` (`LineMap.lean`) turn into the
  control-flow value.
- Batch 13 proofs, part (b) (whitespace, joinings, comments and line ends), added 439 lines to
  `lean/Proofs/Lexical/`: `LineBlanks.lean` 302, `LineTokens.lean` 137. No Rust, no
  specification and no earlier proof changed. Each module builds in under 15 s. Traps: `simp`
  rewrites `l.getD i 0` to `l[i]?.getD 0` and then no longer matches hypotheses in the `getD`
  form, so the byte is generalised to a variable (`generalize ha : s.getD i 0 = a`) before the
  case split; `simp only [u8_eq_iff]` does not see through `≠`, add `ne_eq`; a `simp only` that
  reduces a field equality to `True` leaves `True` in the conjunction, so the remaining
  components are closed with `by trivial` rather than `rfl`.
- Batch 13 proofs, part (c) (indentation), added 669 lines to `lean/Proofs/Lexical/`:
  `LineIndent.lean` 257, `LineStart.lean` 412. No Rust, no specification and no earlier proof
  changed. Each module builds in under 15 s. Traps: a structure instance written over two lines
  must start its second line of fields at the column of the first field, or the parser stops at
  the line break (`expected '}'`); with `open Aeneas.Std Result`, `bind` in a `simp` list is
  `Result.bind`, so a specification `do` block over `Except` unfolds with `Bind.bind`,
  `Except.bind`, `Pure.pure` and `Except.pure`; after `step` on a loop that returns a tuple,
  `subst` the tuple's names (`subst i i1 …`), not the equations, or `subst` keeps the tuple's
  names and drops the existential ones; a goal about `(abs state).indents` does not match a
  lemma about `indentsOf state` until it is rewritten by a `rfl` equation; `Vec.set` needs
  `alloc.vec.Vec.set_val_eq` before list lemmas apply. Under `IndentInv` the `lex_dedents` loop
  needs only `levels` as its measure, where `lex_dedents_loop_spec` (`Tokenize.lean`, under
  `Book`) needs `levels + (1 if indent > 0)`.
- Batch 13 proofs, part (d) (the token dispatch), added 335 lines to `lean/Proofs/Lexical/`:
  `LineMoves.lean` 245, `LineDispatch.lean` 90. No Rust, no specification and no earlier proof
  changed. Each module builds in under 20 s. Traps: `lex_quoted_stack` and `lex_number_eq` take
  the call's result as an equation (`scan_prefix source pos = ok (quote_at, pfx)`,
  `starts_number source pos = ok true`), which `step` does not give: `ok_of_spec` turns a
  `⦃ ⦄` triple into `∃ v, m = ok v ∧ p v` (`cases` on `Result` has the cases `ret`, `vis` and
  `div`), then `rw` and `simp only [bind_ok]` (not `bind_tc_ok`) continue the `do` block. A
  Boolean test of the Rust is matched with the specification's by rewriting the specification's
  condition to the Rust's Boolean variable and `cases` on it, so both `if`s reduce together.
  `step` already reduces a final `ok x ⦃ P ⦄` to `P x`.
- Batch 13 proofs, part (e) (the main loop and `tokenize_correct`), added 481 lines to
  `lean/Proofs/Lexical/`: `LineStep.lean` 208, `LineLoop.lean` 273, and `tokenize_correct` to
  `crates/seedbed_python/grammar/theorems.txt`. No Rust, no specification and no earlier proof
  changed. `LineStep` builds in 14 s, `LineLoop` in 16 s; `make verify` took 71 s with the rest
  built. Traps: `lex_step_spec` (`Inv` and progress, `Tokenize.lean`) and `lex_step_eq`
  (`Steps`) are two triples about the same call, which `WP.spec_and` joins, so
  `step with WP.spec_and A B as ⟨r, h1, h2⟩` gives both; the Rust's `lex_code` writes
  `{ state with pos }` without `at_line_start := false` when it is already false, so
  `token_tail` takes the specification's state as its own argument with `abs st = sp`, and
  `abs_pos` gives that equation; `scalar_tac` hit the recursion limit on `n ≤ n + 1` in
  `finish_eq`'s context, and `simp only [specToks, …] at h` on an equation of token lists did too,
  so `Nat.le_succ` and `unfold specToks at h` with `rw [List.length_map, …]` replace them; a
  specification `match` on a value the Rust also computes (`line_start`, `step`, `encodings`)
  is generalised (`generalize hx : … = x at h ⊢`) before `rcases` on the Rust's result, so
  `Steps` rules out the mixed cases by `.elim`.
- Batch 14 (tree types generated from `Python.asdl`) added `tools/gen_tree.py` (339 lines) and
  replaced the hand-written `tree.rs` (149 lines) with the generated one (613 lines: 81 node kinds,
  5 enumerations, 4 list types, `Tree` and its 5 push functions). Generated Lean: `Types.lean`
  507 to 793 lines, `Funs.lean` 9195 to 9849, `partial_fixpoint` 96 to 101 (the push loops and
  `has_float_mark`); the `mutual` block keeps its 71 members and grows from 2703 to 2816 lines.
  Hand-written Lean: 602 lines added and 265 removed in `lean/Proofs/Parser` and
  `lean/Spec/Actions.lean`, which now has its own `Constant` (the spec does not classify
  numbers; `meaning` maps int, float and complex to `Number`). The parser's arena became a `Tree`,
  so `Means`, `Agrees`, `MemoCorrect` and `Grow` take a `View` instead of `s.nodes.val`
  (`parse_pass_stmt_spec` reads `(viewOf s)` where it read `s.nodes.val`); no theorem lost a
  hypothesis or a conclusion. New lemmas: `tree_push_spec`, the loops of `push_list` and
  `push_cmp_operators`, `number_kind`, `slice_le`. `make translate`: 68 s before, 57 s after.
  `make verify` warm: 55 s before and after. Cold (`rm -rf lean/.lake/build`, with the lexical
  proofs of Batches 11 to 13 included): 381 s after.
- Batch 15 (`make ast`) added `NodeKind::has_position` to the generated `tree.rs` (22 lines), so
  `Funs.lean` grows by 20 lines (9849 to 9869) and `Types.lean` keeps 793; no proof changed. The
  comparison is `examples/tree.rs` (244 lines), the generated `examples/tree/fields.rs` (729),
  `tools/diff_ast.py` (172) and 150 lines more in `tools/gen_tree.py`, with 96 fixtures and 3
  refusals under `resources/ast/spine` and `resources/reject/spine`.
- Batch 30 (argument rules `arguments`, `args`, `kwargs`, `starred_expression`, `kwarg_or_starred`, `kwarg_or_double_starred`) Rust, part 1: `arguments` stays in `expression.rs` and returns the Call's `(args, keywords)` as `(Vec<NodeId>, Vec<NodeId>)`, without a memo entry (the memo holds node ids only and `primary` is the one caller); `args` and `kwargs` return the same pair, `kwargs` as `(starred, keywords)` with the starred items classified by the `*` token that starts them (`kwarg_or_starred` and `kwarg_or_double_starred` return a `Keyword` or `Starred` node id). `_PyPegen_collect_call_seqs` is `positional ++ starred` in `positional_arguments`, `_PyPegen_join_sequences` is `double_starred_after`, and no dummy Call node is built. A `Keyword` carries `arg: Some(range of the NAME)` or `None` for `**`; the Lean `Node.keyword` carries the same span, which `meaning` checks. `RuleValue` and the dispatcher are unchanged (`kwargs` reuses `from_arguments`). New `Separated::CommaArgument`; two private gather loops over `KeywordGather`. `MAX_DEPTH` 832 to 800 (see Parser). Lean groundwork: `Rule.written` arms, six actions in `Actions.lean` (`Node.keyword`, `keywordArgs`, `argumentNodes`), `Bridge.meaning` arm for `Keyword`, ranks 47 to 41 in `Step.lean`, seven examples in `Spec/Examples.lean` replacing `call_with_argument_refused_while_arguments_is_stubbed`.
- Batch 31 (proofs of the argument rules): `parse_starred_expression_spec`, `parse_kwarg_or_starred_spec`, `parse_kwarg_or_double_starred_spec`, `parse_kwargs_spec`, `parse_args_spec` and `parse_arguments_spec` are fields of `AllSpec` and left `pending_proofs.txt`; `StubsAgree` lost `starred_expression` and `arguments` (15 fields now). The mutual block is 145 `partial_fixpoint` definitions and 5639 lines (126 and 4928 before the argument rules), no external function and no `axiom`. `arguments` has no `Memoized` entry although `python.gram` marks it `(memo)`: the specification has no memo and a memoised rule only adds entries that `MemoCorrect` already constrains, so `RuleSpec` for an unmemoised rule says the same; `primary` is its only caller. The three rules that return a pair of vectors use `SpecG` over `Hitty ArgsT` (`KwargsAlts.lean`), and `arguments` gives `ArgsSpec` to `primary` through `argsSpec_of_specG`. `Hitty.bound` now takes the hit's start and end besides the arena size, and has a `shift` law: `ArgsT`'s bound says `starred.len + keywords.len + start <= end + 1`, which is what the capacity of `seq_extend` in `positional_arguments` needs; the dict instances ignore the two new arguments. New files in `lean/Proofs/Parser`: `StarredExpression`, `KwargRules` and `NamedKeyword` (the three single-token rules), `KwargShape`, `KwLoop`, `KwLoop2`, `KwGather`, `KwGather2`, `KwGather3` (the gather over `kwarg_or_starred` and `kwarg_or_double_starred` that classifies items by their `*` token, `RepPostK`, `KSplit`), `KwargsAlts`, `KwargsAlt0`, `KwargsRule` (`kwargs`, three alternatives), `ArgGather` (`GA`, `CollectsA`, `repeat_loop_stepA`, the copy of the slices gather for the element `elemA` with `argumentNode` decoding of the three tree shapes), `ArgItem` (`not_followed_gen`, a lookahead over any `AltSpec`, `argX_alt`, `elem_alt`), `ArgGatherAlt`, `ArgsGather`, `ArgsAlt0`, `ArgsRule` and `ArgumentsRule` (`argK`, the `opt` and `&')'` tail), about 2740 lines of hand-written Lean. Traps: `rfl` between the Rust's flat `match` chain and an `orElseG` chain fails (the auxiliary matchers differ and `Result` has the `vis` constructor), so `parse_kwargs_eq` and `parse_args_eq` rewrite one bind at a time with `refine congrArg (fun k => Std.bind _ k) ?_` and `funext`, then `cases` on each control-flow value; `step as` takes at most three names; a lint-clean `all_goals first` in `Total.lean` must list only alternatives that run, and `first | (simp_all [..]; scalar_tac) | simp_all [..]` replaces a `done` guard that the linter calls redundant.
- Batch 32 (string rules, Rust and groundwork): `string`, `strings`, `fstring`, `fstring_middle`, `fstring_replacement_field`, `fstring_conversion`, `fstring_full_format_spec`, `fstring_format_spec` and `annotated_rhs` are written in `parser/string.rs` and `action.rs` (Strings under Architecture), with fixtures under `resources/ast/fstring`, `string` and `strings`. Lean groundwork: `Rule.written` arms, the string actions in `Actions.lean` (literal ports of the Rust helpers, see Strings), their `meaning` arms in `Bridge.lean`, `Memoized::Strings`.
- Batch 33 (proofs of the string rules): `parse_<rule>_spec` for the nine rules are fields of `AllSpec` and left `pending_proofs.txt`; `StubsAgree` lost `strings` and gained `tstring` (15 fields, as before). The mutual block is 161 `partial_fixpoint` definitions and 6191 lines (145 and 5639 before). Against `efeedb4`, the whole commit `f33091a` changed 391 files (11748 insertions, 1072 deletions): 264 files and 1665 lines added under `crates` (fixtures included), 2636 added and 664 removed in the generated Lean, 7400 added and 331 removed in hand-written Lean under `lean/Proofs` and `lean/Spec` (new files `String*.lean` in `lean/Proofs/Parser`, about 4000 lines). `make verify` warm: 175 s wall, 859 s user. `parse_strings_spec` depends on the body of the `tstring` stub (Strings). A review found that a line continuation after the `}` that closes `\N{...}` stayed in a middle `Constant`'s range where CPython trims it; the fix changed `pair_step`, `lastPairLoop` and `pairModel` by one value (the closing `}` sets the last piece end) and added fixtures `fstring_middle__11` to `19`. A later fix made `parse_fstring_full_format_spec` return a bare `Constant` when the format spec holds two or more text pieces (`f"{x:\N{DIGIT ONE}a}"`), as CPython and the t-string rule do: `fullFormatSpecAction` tests `textPieces` like `tstringFullFormatSpecAction`, `FstringFullTail.lean` and the totality lemma follow `TstringFullTail.lean`, and `fstring_full_format_spec__18` to `25` cover it.
- Batch 34 (t-string rules, Rust): `tstring`, `tstring_middle`, `tstring_replacement_field`, `tstring_full_format_spec`, `tstring_format_spec`, `tstring_format_spec_replacement_field` and the third alternative of `strings` (`template_strings`, `concatenate_tstrings`, `build_interpolation`) are written in `parser/string.rs` and `action.rs`; `tstring` is memoised (`Memoized::Tstring`); fixtures under `resources/ast/tstring` and `reject/tstring`. Lean groundwork: `Rule.written` arms, `tstringAction`, `tstringFieldAction`, `tstringFullFormatSpecAction`, `concatenateTemplates` in `Actions.lean`, `Interpolation` and `TemplateStr` arms of `meaning` in `Bridge.lean`, ranks. The mutual block is 175 `partial_fixpoint` definitions and 6766 lines. Depth: see Parser.
- Batch 35 (proofs of the t-string rules): `parse_tstring_spec`, `parse_tstring_middle_spec`, `parse_tstring_replacement_field_spec`, `parse_tstring_full_format_spec_spec`, `parse_tstring_format_spec_spec` and `parse_tstring_format_spec_replacement_field_spec` are fields of `AllSpec` and left `pending_proofs.txt` (120 names, as many as `pending_functions.txt`); `StubsAgree` lost `tstring` (14 fields). New files in `lean/Proofs/Parser`: `Tstring*.lean` (the step lemmas, `TstringConcat` for `concatenate_tstrings`, `TstringPlusLoop`) and `StringsTemplate`, which holds the third alternative of `strings`. The action of `strings` now reads the `tstring+` items with `nodesOf` (the plus items are `.val` nodes, not `.alt`). Name clashes between the f-string and t-string files were resolved by renaming (`kind_tstart`, `kind_tend`).
- Batch 36 (lambda rules, Rust and groundwork): `lambdef` stays in `expression.rs` (so the generated `Rule::Expression2(ExpressionRule2::Lambdef)` is unchanged), the ten `lambda_*` rules are in `parser/lambda.rs` and `default` (`'=' expression`, `invalid_default` dropped) in `parser/parameter.rs`. Every rule descends once and calls its callees at the smaller budget. `lambda_param_no_default`, `lambda_param_with_default`, `lambda_param_maybe_default`, `lambda_slash_no_default` and `lambda_slash_with_default` try the `','` then the `&':'` alternative through one helper with the enum `Follow`; `lambda_parameters` has one helper per alternative and the loops `repeat_param_no_default`, `repeat_param_with_default`, `repeat_param_maybe_default` in their own functions. A parameter is an `Arg`, a default a `NameDefaultPair { arg, value: Option<NodeId> }`, `lambda_slash_with_default` a `SlashWithDefault { plain_names, names_with_defaults }` and `lambda_star_etc` a `StarEtc { vararg, kwonlyargs, kwarg }`; they are `pub` in `parser.rs`, re-exported from `lib.rs`, and `RuleValue` gained `Parameter`, `SlashDefaults` and `StarParameters` (wrappers `from_parameter`, `from_slash_defaults`, `from_star_parameters` in `tools/gen_dispatch.py`). An `Arguments` node ranges from the first token of the parameters to the last, an empty one (`lambda: 0`) at `finish`'s empty range, from the colon to the end of `lambda`. Aeneas refuses `if let Some(v) = items[i].value` ("Not allowed to expand enumerations with several variants"): the field is read into a local first. `Option` fields in a struct passed by reference (`&Option<T>`) are refused by clippy, so `make_arguments` takes the struct by value and destructures it. `make translate` gives no external function and no `axiom`: the mutual block is 199 `partial_fixpoint` definitions and 7815 lines (175 and 6786 before), `Funs.lean` 20356 lines and `Types.lean` 1278. Fixtures: 104 under `resources/ast/lambda` and 32 under `resources/reject/lambda`; `tests/lambda_rules.rs` pins the shapes and ranges; 600 random lambda programs matched `ast.parse` (276 accepted, 324 refused by both). Lean groundwork: `Rule.written` arms for the twelve rules, `Node.arg`, `Node.arguments` and `Node.lambda` and `Value.param`, `Value.slashDefaults` and `Value.starEtc` in `Actions.lean` with the actions `lambdefAction`, `lambdaParametersAction` and one per rule, the `meaning` arms of `Arg`, `Arguments` and `Lambda` in `Bridge.lean` (the identifier text is not read), ranks 36 to 32 and 21 in `Step.lean`. The proofs are Batch 37.
- Batch 37 (proofs of the lambda rules): `parse_lambdef_spec`, `parse_default_spec`, `parse_lambda_params_spec`, `parse_lambda_parameters_spec`, `parse_lambda_slash_no_default_spec`, `parse_lambda_slash_with_default_spec`, `parse_lambda_star_etc_spec`, `parse_lambda_kwds_spec`, `parse_lambda_param_no_default_spec`, `parse_lambda_param_with_default_spec`, `parse_lambda_param_maybe_default_spec` and `parse_lambda_param_spec` are fields of `AllSpec` and left `pending_proofs.txt` (108 names, as many as `pending_functions.txt`); `StubsAgree` lost `lambdef` (13 fields). 91 rules written in full, 108 stubs. The mutual block is 199 `partial_fixpoint` definitions and 7815 lines, as after the Rust. New files: 49 `Lambda*.lean` in `lean/Proofs/Parser`, 6287 lines, and `TotalBase.lean`, 651 lines. `lambda_slash_no_default` is a `ListSpec`; `lambda_param_with_default`, `lambda_param_maybe_default`, `lambda_slash_with_default` and `lambda_star_etc` return a `NameDefaultPair`, a `SlashWithDefault` and a `StarEtc`, so they are `SpecG` over three new `Hitty` instances (`LambdaHitty.lean`, with `MeansPair`, `MeansPairs`, `PairBound`); the rest are `RuleSpec`. `HitSz sz toks pos` (`LambdaBase.lean`) is `HitOk` for a hit whose size `sz value` (the number of list entries, `vecSz`, `slashSz`, `starSz`) fits between the start and the end of the match: a loop that builds a sequence of `n` entries from `n` tokens needs it for the capacity of `seq_extend` and `add_list`, and `HitSz.hitEnd` gives back `HitEnd`. `Total.lean` was split because the lambda totality lemmas made it take 196 s: `TotalBase.lean` holds `AllD` and every lemma that does not mention a lambda function, `LambdaTotal.lean` (218 lines) the loops and the `parse_lambdef_total` family, and `Total.lean` (2416 lines, 2916 before) the induction `allD` and `parse_total`. The proofs: `make_arguments_means` and `finish_parameters_means` (`LambdaParamsMake.lean`, `LambdaParamsFinish.lean`) prove that the `Arguments` node built from the five parts means `Spec.arguments` of the content lists, through `arguments_means` and the `*_content` lemmas of the pair helpers; `LambdaParams*` has one file per alternative of `lambda_parameters` (`LambdaParamsAlt0` to `Alt4`) and the node and action helpers they share; `LambdaFollowAlt.lean` proves the `','` then `&':'` alternatives of `Follow` for `lambda_param_no_default` and `lambda_slash_no_default`. `lambdef` is `LambdaDef*.lean`: the optional `[lambda_params]` is an `opt (ref ..)` in the specification, lifted by `lift_opt_some` and `lift_opt_none` (`agree_bind` over `optRefK`, as `lift_ref` does for a plain reference), and the rest of the rule after the optional is `lambdefTail`, a definition equal to the Rust by `rfl` (`LambdaDefTail.lean`) whose two cases, parameters present (`lambdef_tail_some`) and absent (`lambdef_tail_none`), are separate theorems because the absent case builds the empty `Arguments` node. That node ranges over an empty match, so `make_arguments_means` (which needs `start < end`) does not apply: `empty_arguments_means` and `add_node_empty` (`LambdaEmptyArgs.lean`) prove that it means `.arguments [] [] none [] [] none [] (extra toks (p + 1) (p + 1))` through `end_offset_solid` and `extra_eq_solidStop`, which is what `lambdefAction` says. `Spec/Examples.lean` has two lambda examples (`lambda: x`, `lambda x: x`) checked by `decide +kernel`. Traps: a field of `AllSpec` named `expression` makes `expression.parse_lambdef` in a later field a projection, so the fields name the functions as `parser.expression.parse_lambdef`; `lco_err` already exists for `AgreesL` (the new one for `Agrees` is `lco_errN`); `step with ... as ⟨r, s, t1, ..., t6⟩` cannot destructure an `AltPost`, which is a definition: name the post and `obtain` it.
- Batch 38 (star targets, Rust and groundwork; the proofs are Batch 39) Rust: `star_targets`, `star_targets_list_seq`, `star_targets_tuple_seq`, `star_target` (memo), `target_with_star_atom` (memo) and `star_atom` are in `parser/target.rs` with `star_target_raw` and `target_with_star_atom_raw`; `Memoized` gained `StarTarget` and `TargetWithStarAtom` with their `MemoRow` fields. The two sequence rules return a `Vec<NodeId>` (`RuleValue::Nodes`), and `repeat_star_target` is the loop of `(',' star_target)*`, as `repeat_star_named_expression`. `target_with_star_atom` calls the stubs `t_primary` and `t_lookahead` (Batch 40), so its first two alternatives cannot match yet and attribute and subscript targets do not parse; `slices` is written. Every rule descends once and no helper descends. The mutual block is 218 `partial_fixpoint` definitions and 8555 lines (199 and 7816 before); `Funs.lean` is 21093 lines (20356), `Types.lean` 1282, no external function and no `axiom`. Fixtures: `resources/ast/star_target` (38 files) and `resources/reject/star_target` (16), and `resources/ast/comprehension` (33 files, 22 moved from the plan assets, 11 new: calls with a generator, nested comprehensions in every position), which come back now that `star_targets` is real; `tests/comprehension_rules.rs` runs its four formerly ignored tests, and `tests/target_rules.rs` has the list rules, the comma rules and the attribute and subscript targets that stop at the name. Depth, measured as above on a spawned debug thread, smallest stack in KiB (deepest accepted levels): `[0 for (((x))) in y]` 199 and `(x,)` 199 (stopped by the lexer's 200 brackets; 381 KiB), `[0 for [[x]] in y]` 192 (709), `[0 for (a, (a, b)) in y]` 192 (850), `[0 for [a, [a, b]] in y]` 192 (787), `(*a, (*a, b))` 192 (850); comprehensions with the real `star_targets`: `[x for x in [x for x in ...` 42 (912), `(x for x in ...` 43 (927), `{x for x in ...` and `{k: v for k in ...` 42 (927), `[[[x for x in y] ...` 36 (818), `x | [x for x in ...` 42 (943), `[x for x in y if x | [...` 42 (959), `[x for x in y if [x]` 19 (834); the plain parentheses stay at 38 (865). The worst is 959, within the 1024 KiB half of the stack, so `MAX_DEPTH` is unchanged and `deepest_accepted_target_and_comprehension_chains_fit_a_default_thread` pins them (release not re-measured). Lean groundwork: `Rule.written` arms, six actions in `Actions.lean` (`Store` nodes; the list rules return `Value.nodes`), `meaning` needs no change (it reads the `ctx` of `Starred`, `Tuple`, `List`, `Attribute`, `Subscript` and `Name`), `memoAt` and `specRule` arms, ranks `star_targets`, `star_targets_list_seq` and `star_targets_tuple_seq` 30, `star_target` 29, `target_with_star_atom` 28, `t_primary` 27, `star_atom` 22, `t_lookahead` 20 in `Step.lean`, and `Spec/Examples.lean` runs its comprehension examples through the real `star_targets` (the one-name test stub is gone; `Spec.Examples` builds in 39 s). `lake build SeedbedPython Spec Proofs.Grammar` passes.
- Batch 39 (proofs of the star_target rules): `parse_star_targets_spec`, `parse_star_targets_list_seq_spec`, `parse_star_targets_tuple_seq_spec`, `parse_star_target_spec`, `parse_target_with_star_atom_spec` and `parse_star_atom_spec` are fields of `AllSpec` and left `pending_proofs.txt` (102 names, as many as `pending_functions.txt`); `StubsAgree` lost `star_targets` and gained `t_primary` and `t_lookahead` (14 fields, from 13). 97 rules written in full, 102 stubs; the mutual block is unchanged (218 `partial_fixpoint` definitions, 8555 lines). `star_targets` and `star_target` are `RuleSpec`, the two sequence rules `ListSpec`, `target_with_star_atom` reaches `t_primary` and `t_lookahead` only through the stub hypotheses of `StubsAgree`, so its attribute and subscript alternatives are proved for any stub body and are still dead code in the Rust. `for_if_clause` now reads `star_targets` from the induction (`(ih c _).star_targets`) instead of `hs.star_targets`. New files in `lean/Proofs/Parser`, 2734 lines: `StarAtom` (85), `StarAtomList` (255), `StarAtomParen` (222), `StarAtomTuple` (255), `StarTarget` (166), `StarTargetStep` (64), `StarTargetTotal` (153), `StarTargetsListSeq` (195), `StarTargetsLoop` (154), `StarTargetsSeveral` (233), `StarTargetsStep` (67), `StarTargetsTuple` (191), `StarTargetsTupleSeq` (59), `StarTwsa` (75), `StarTwsaAttr` (163), `StarTwsaBase` (88), `StarTwsaLook` (81), `StarTwsaSub` (69) and `StarTwsaSubSpec` (159); every one builds in under 7 s. `Total.lean` grew from 2416 to 2504 lines and `TotalBase.lean` from 651 to 699 (the lemmas that mention the star-target functions are in `StarTargetTotal.lean`, between the two, so `Total.lean` does not grow past what it took to build before); `Assembly.lean` gained 51 lines and `Step.lean` 8. In `Spec/Examples.lean` the comprehension examples run through the real `star_targets`; the file builds in 35 s alone. The `rank` proof obligations were `by simp [rank ...]` at 115 sites (not 130 as first counted) across `lean/Proofs/Parser`: they are now `by decide`, with no statement changed. `clause_after_for_total` (`Total.lean`) takes the hypothesis `pos + 1 + (if is_async = 1 then 1 else 0) <= toks.length` where it took `pos <= toks.length`, because the new `star_targets` is real and `clause_after_for` reads `for` and then the targets; the hypothesis is a field of `AllD.clause_after_for`, and `parse_for_if_clause_total` discharges it with `auto_total`'s side-goal step from the `at` tests that precede the call (`for`, and `async` then `for`); it appears in no theorem of `theorems.txt`. Trap: `StarAtomTuple.lean` first defined `starTupleAlt`, `starTuple_means` and others that `StarTuple.lean` (the `star_expressions` tuple) already has; the star-target ones are now `starTgtTuple*`.
- Batch 40 (the target rules `t_primary`, `t_lookahead`, `single_target`, `single_subscript_attribute_target`, `del_targets`, `del_target`, `del_t_atom`, Rust and groundwork) Rust: all seven are in `parser/target.rs`. `t_primary` is left-recursive and memoised (`Memoized::TPrimary`, `t_primary_raw`) and calls the written `atom`, `genexp`, `arguments`, `slices` and `t_lookahead`; `del_target` is memoised (`Memoized::DelTarget`, `del_target_raw`); both added a `MemoRow` field. `t_lookahead` (`&('(' | '[' | '.')`) returns `Step<()>` and the dispatcher `RuleValue::Lookahead` (wrapper `from_lookahead` in `tools/gen_dispatch.py`); `del_targets` returns `Vec<NodeId>` (`RuleValue::Nodes`). The attribute and subscript targets now parse where `target_with_star_atom` reaches them (comprehension targets: `[0 for a.b in y]`); `assignment` and `del_stmt` are still stubs, so no statement reaches `single_target` or `del_target`. 104 rules written in full, 95 stubs. The mutual block is 235 `partial_fixpoint` definitions and 9396 lines (218 and 8555 before); `Funs.lean` is 22013 lines (21093), `Types.lean` 1287 (1282), no external function and no `axiom`. Depth: see Parser; the worst shape is `f(f(...)).a` at 961 KiB, so `MAX_DEPTH` stays 800, and the pinned accepted counts of the comprehension target shapes fell (parentheses 199 to 38, `[` 192 to 36) because the attribute alternatives now put `t_primary` on the cycle. Lean groundwork: `Rule.written` arms for the seven rules, and `Rule.written` and `spineAction` lost their catch-all: the 95 stubs are listed by name (a stub gets written by deleting its name from both lists, and the compiler now refuses a rule that is in neither), seven actions in `Actions.lean`, `memoAt` and `specRule` arms for the two new memo entries, ranks in `Step.lean`, `StubsAgree` lost `t_primary` and `t_lookahead` (12 fields, from 14).
- Batch 41 (proofs of the target rules): `parse_t_primary_spec`, `parse_del_target_spec`, `parse_single_target_spec`, `parse_single_subscript_attribute_target_spec` and `parse_del_t_atom_spec` are `RuleSpec`, `parse_del_targets_spec` is `ListSpec` and `parse_t_lookahead_spec` is `LookaheadSpec` (`SpecG` of a `Hitty ()` instance, `LookaheadInst.lean`); all seven are fields of `AllSpec` (104 fields) and left `pending_proofs.txt`, and are in `theorems.txt`. `target_with_star_atom` now reads `t_primary` and `t_lookahead` from the induction (it used `hs.t_primary` and `hs.t_lookahead`), so its attribute and subscript alternatives are proved against the real rules, and `parse_target_with_star_atom_step` takes `hP`, `hL`, `hS` and `hA`. `t_primary` is the left-recursive shape with `lr_stepG` (`TPrimary*.lean`); `del_target` is memoised (`DelTarget.lean`), `del_targets` a gather (`DelTargets*.lean`). New files in `lean/Proofs/Parser`, 3288 lines in 24 files, among them `TPrimary`, `TPrimaryAttr`, `TPrimaryBase`, `TPrimaryCall`, `TPrimaryCall2`, `TPrimaryGen`, `TPrimaryStep`, `TPrimarySub`, `TLookahead`, `LookaheadInst`, `SingleTarget`, `SingleTargetSub`, `DelTAtom`, `DelTAtomList`, `DelTAtomTuple`, `DelTarget`, `DelTargets`, `DelTargetsLoop`, `DelCtx`, `DelCtxInv`, `NameCtxProd`, `ParenGen` and `TargetTotal` (the totality lemmas). `stubsAgree_noMatch` has 12 fields. No statement of an existing top-level theorem changed.
- Batch 42 (the assignment rules `assignment`, `augassign`, `return_stmt`, `break_stmt`, `continue_stmt`, Rust and groundwork) Rust: all five are in `parser/statement.rs`. `assignment` has four alternatives in four functions (`annotated_name`, `annotated_target`, `chained_assignment` with its own loop `repeat_assigned_target`, `augmented_assignment`); the optional `['=' annotated_rhs]` is `annotation_value`, which gives `(Option<NodeId>, end)`; the cut of the last alternative has no code of its own; `TYPE_COMMENT` never matches, so `Assign.type_comment` is `None`. `augassign` returns `Step<Operator>` (the tree's enum, `RuleValue::Operator`, wrapper `from_operator`, registered in `tools/gen_dispatch.py`). `(a).b: int = 1` is refused here and by CPython: the group `'(' single_target ')'` is an ordered choice taken first, so the annotation alternative fails at `.`. 109 rules written in full, 90 stubs. The mutual block is 248 `partial_fixpoint` definitions and 10032 lines (235 and 9396 before); `Funs.lean` is 22644 lines, `Types.lean` 1288, no external function and no `axiom`. Depth: assignment targets are tried before the expression, and `t_primary`, `atom` and the rules under it are memoised, so the target attempt fills the memo at a shallower budget and the expression path reuses it: every statement-level nesting count rose by one or two (parentheses 38 to 40, `f(` 45 to 46, `[` 36 to 37, comprehension 42 to 43), the pinned counts in `parser.rs` were raised, and the new shapes are in `deepest_accepted_assignment_chains_fit_a_default_thread`. The worst shapes, `f(f(...)).a = 1` and `f(a=f(a=...)).b = 1`, need between 950 and 1000 KiB of debug stack on a spawned thread (850 KiB fails, 1000 KiB passes), under the 1024 KiB half, so `MAX_DEPTH` stays 800; the least nesting of plain parentheses is 38 (`a: (...)`, `a += (...)`, `return (...)`). A differential run of 75000 generated programs and mutations against `ast.parse` (assignments of every target kind, chained, annotated, augmented, `return`, `break`, `continue`, `;`, comments) found no difference except the statement `yield`, whose rule is still a stub. CPython's `invalid_assignment` is not modelled and no input was found that seedbed accepts and CPython refuses. Lean groundwork: `Rule.written` arms, `Node` gained `returnStmt`, `breakStmt`, `continueStmt`, `assign`, `augAssign`, `annAssign` and `Value` gained `op`; the actions are in `Actions.lean` (`assignmentAction`, `augassignAction`, `returnStmtAction`, ...), `meaning` has the six `Stmt` arms (and `meaning_le_gen` two more alternatives), `augassign` has rank 20 in `Step.lean`, `from_operator_spec` is in `Dispatch.lean`. `assignment`, `return_stmt`, `break_stmt` and `continue_stmt` are in `StubsAgree` and `Helpers.lean` has their stub totality lemmas, so their proofs land together (Batch 43).
- Batch 43 (proofs of the assignment rules): `parse_assignment_spec`, `parse_return_stmt_spec`, `parse_break_stmt_spec` and `parse_continue_stmt_spec` are `RuleSpec`, `parse_augassign_spec` is `AugassignSpec` (`SpecG` of a `Hitty Operator` instance, `OperatorInst.lean`, no `Room` and no callee); all five are fields of `AllSpec` (109 fields), are in `theorems.txt` and left `pending_proofs.txt`. `StubsAgree` lost `assignment`, `return_stmt`, `break_stmt` and `continue_stmt` (8 fields, from 12) and `stubsAgree_noMatch` has 8. `simple_stmt` now reads those four from the induction (`(ih c _).assignment` and so on) instead of `hs.<rule>`. `parse_assignment_step` takes `hE`, `hA`, `hS`, `hP`, `hT` (the callees `expression`, `annotated_rhs`, `star_targets`, `single_target`, `single_subscript_attribute_target`) and `hO` (`augassign`). New files in `lean/Proofs/Parser`: `AssignmentAug`, `AssignmentBase`, `AssignmentChain`, `AssignmentChainAlt`, `AssignmentLoop`, `AssignmentName`, `AssignmentOp`, `AssignmentStep`, `AssignmentTarget`, `AssignmentTargetAlt`, `AssignmentTotal`, `AugassignSpec`, `AugassignStep`, `BreakContinue`, `OperatorInst` and `ReturnStmt`. `Means` does not check `Assign.type_comment`. No statement of an existing top-level theorem changed.
- Batch 44 (simple statements `global_stmt`, `nonlocal_stmt`, `del_stmt`, `yield_stmt`, `assert_stmt`, `type_alias`): all in `parser/statement.rs`, fixtures under `resources/ast/simple` and `resources/reject/simple`, `tests/simple_rules.rs`. `global` and `nonlocal` push the names' ranges with `Tree::push_identifiers` and keep the `IdentifierList`; `del` ends before its `;` or `Newline` (a positive lookahead); `type_alias` calls the stub `parse_type_params`, which now returns `Step<Vec<NodeId>>`, and stores an empty `NodeList` when it does not match. Lean: `Node.globalStmt`, `nonlocalStmt` (the number of names), `deleteStmt`, `assertStmt`, `typeAlias`, their actions and `meaning` arms; `Means` checks the number of names of a `global` or `nonlocal`, not their text. The deepest accepted input of each new shape needs at most 961 KiB of debug stack (the same as `f(f(...)).a = 1`), `MAX_DEPTH` is unchanged. A differential run of 24000 random programs found no difference from `ast.parse`; no new CPython difference.
- Batch 45 (proofs of the simple rules): `parse_global_stmt_spec`, `parse_nonlocal_stmt_spec`, `parse_del_stmt_spec`, `parse_yield_stmt_spec`, `parse_assert_stmt_spec` and `parse_type_alias_spec` are `RuleSpec`, fields of `AllSpec` (115 fields), in `theorems.txt`, and left `pending_proofs.txt` (84 names, as many as `pending_functions.txt`). 115 rules written in full, 84 stubs. `StubsAgree` lost `del_stmt`, `yield_stmt`, `assert_stmt`, `global_stmt`, `nonlocal_stmt` and `type_alias` and now has 3 fields, `import_stmt`, `type_params` and `compound_stmt`; `type_params` is a `ListSpec` field (the Rust stub returns `Step<Vec<NodeId>>`, `stub_list_spec` in `StubsNoMatch.lean` discharges it at `noMatchStubs`), and `parse_type_alias_step` takes it as `hL`, so the proof of `type_alias` holds for any body of `type_params`. `simple_stmt` now reads these six from the induction instead of `hs.<rule>`. `View` has a fifth list, `ids` (the arena's `identifiers`), so `View.Sub`, `View.Big` and `View.push` cover it, and `meaning` reads a `Global` or `Nonlocal` through `slice v.ids`: `Means` checks that the slice of identifiers exists and its length (the Spec's `Node.globalStmt` and `nonlocalStmt` carry the number of names), not the text of the names, which is the existing identifier gap. `del_stmt` ends with the lookahead `&(';' | NEWLINE)`, whose proof needs the end of `del_targets` to be solid: `DelSolid` (`DelTargetsSolid.lean`) says that `parse_del_targets`, run in any state that meets the hypotheses of `RuleSpec`, returns a match that does not end right after a layout token (`SolidEndL`), and `del_targets_solid_step` proves it from the `RuleSpec` of `del_target` alone; `parse_del_stmt_step` takes it as `hD` next to `hL` (the `ListSpec` of `del_targets`), and `allSpec` supplies it with `del_targets_solid_step`. New files in `lean/Proofs/Parser`: `AssertStmt`, `DelStmt`, `DelTargetsSolid`, `GlobalStmt`, `GlobalStmtAlt`, `GlobalStmtRule`, `IdList`, `NamesLoop`, `SimpleTotal` (the totality lemmas of the six rules, imported by `Total.lean`), `TypeAlias`, `TypeAliasAlt`, `TypeAliasTail` and `YieldStmt`, 1973 lines. The mutual block is 254 `partial_fixpoint` definitions and 10333 lines (248 and 10032 before the six rules). The whole of Batches 44 and 45 against `main`: 229 lines added and 33 removed in `crates/seedbed_python/src`, 373 added and 12 removed in the tests and fixtures under `crates` (47 fixtures in `resources/ast/simple`, 32 in `resources/reject/simple`, `tests/simple_rules.rs` 287 lines), 645 added and 267 removed in the generated Lean (`Funs.lean` 23010 lines, `Types.lean` 1300), 2257 added and 171 removed in hand-written Lean. No statement of an existing top-level theorem changed.
- Batch 46 (the import rules `import_stmt`, `import_name`, `import_from`, `import_from_targets`, `import_from_as_names`, `import_from_as_name`, `dotted_as_names`, `dotted_as_name`, `dotted_name`, Rust and groundwork; the proofs are the next batch) Rust: all in `parser/import.rs` except `import_stmt`, which stays in `statement.rs` where its stub was. `dotted_name` is left-recursive and memoised (`Memoized::DottedName`, `MemoRow.dotted_name`); `import_from_targets`, `import_from_as_names` and `dotted_as_names` return `Step<Vec<NodeId>>` (`RuleValue::Nodes`); the two comma gathers use `repeat_separated` with the new variants `CommaDottedAsName` and `CommaImportFromAsName`; the dots of `import_from` are counted by the loop `skip_dots`, and the count is a `usize` narrowed to `u32` with `u32::try_from` (`TooLarge` otherwise). `action.rs` gained `node_text_range`. Fixtures: 88 under `resources/ast/import` and 87 under `resources/reject/import`, `tests/import_rules.rs`. No fixture holds a compound statement (stubs). A differential run of 2500 random import statements (with dropped, duplicated and inserted tokens, spaces, tabs and backslash joinings around the dots) against `ast.parse` found no difference. CPython's action refusals are Known differences. Lean groundwork: `Rule.written` arms, `Node.importAlias`, `importStmt`, `importFrom` (module span, level) and the actions in `Actions.lean`, `meaning` arms in `Bridge.lean` (`Means` checks the name and `as` spans of an alias, the module span and the level of an `ImportFrom`, so it is stronger than for `Global`; `Name.id` of a dotted name stays unchecked, as every `Name.id`), `DottedName` in `memoAt` and `specRule`, ranks 44 (`import_name`, `import_from`), 43, 42, 41 and 40 (`dotted_name`). The mutual block is 268 `partial_fixpoint` definitions and 10940 lines (254 and 10333 before). `import_stmt` is still a field of `StubsAgree`, so the tree is red until its proof lands: the totality lemmas of the nine rules and of `separated_item` (two new `Separated` variants), `parse_import_stmt_total` in `Helpers.lean` and `stubsAgree_noMatch`.
- Batch 47 (proofs of the import rules): `parse_import_stmt_spec`, `parse_import_name_spec`, `parse_import_from_spec`, `parse_import_from_as_name_spec`, `parse_dotted_as_name_spec` and `parse_dotted_name_spec` are `RuleSpec`, `parse_import_from_targets_spec`, `parse_import_from_as_names_spec` and `parse_dotted_as_names_spec` are `ListSpec`; all nine are fields of `AllSpec` (124 fields), in `theorems.txt`, and left `pending_proofs.txt`. 124 rules written in full, 75 stubs. `StubsAgree` lost `import_stmt` and has 2 fields, `type_params` and `compound_stmt`. New files in `lean/Proofs/Parser`: `ImportDots` (`dotScan`, `skip_dots_scan`, `star_dots_exec`), `ImportAlias`, `ImportAsName`, `ImportDottedValue`, `ImportDottedAs`, `ImportDottedAsNames`, `ImportFromAsNames`, `ImportDottedName`, `ImportTargets`, `ImportName`, and for `import_from` `ImportFromBase` (`level_of_ok`, `dotScan_le`), `ImportFromSolid`, `ImportFromDefs` (the two alternatives `fromModFn` and `fromDotsFn` as Lean definitions equal to the Rust by `rfl`), `ImportFromFacts` (`dotScan_lt`, `star_dots3`, `plus_dots3`, `second_ev`, `second_deep`), `ImportFromTail` (`from_finish_spec`, `import_from_means`), `ImportFromMod`, `ImportFromDots` and `ImportFrom` (`parse_import_from_step`, `parse_import_stmt_step`). A match of `import_name` and `import_from` ends after a token the rule checked, which `RulePost`'s `Solid` needs and `ListSpec`'s `SolidL` (`NotEof`) does not give; `DottedSolid` (`dotted_as_names_solid_step`), `FromNamesSolid` (`import_from_as_names_solid_step`) and `TargetsSolid` (`targets_solid_step`, which runs the three alternatives of `import_from_targets` through `orElseV_solid`) state it for the three list callees and the assembly supplies them, as `DelSolid` does for `del_stmt`. The dot count is checked against `Spec.dotCount`, which needs `3 * tokens.length <= U32.max` (`Room`'s third conjunct, `MAX_TOKENS`), so `level_of` never fails inside the rule. `Means` gaps for imports: see Known gaps.
- Hardest steps in the tokenizer: the `lex_dedents` loop, where `levels + (1 if indent > 0)` is the
  measure and the token count bound needs two facts about the indentation stack that only hold
  together (`levels = 0` implies the `tab_to_eight` column of `indent` is 0, and the same column of
  `outer_indents[0]` is 0 while `levels > 0`), so
  that a `Dedent` token never grows `tokens.len() + levels`; and `Ordered` and `GapsAreSpaces`
  over a pushed token, which are statements about neighbouring list indices. In the parser: the
  memo invariant under seed growing (`Seeds`, `SeedsFit`, `rank`), and matching Rust's
  `grow_loop` with `Spec.growLoop` (`Grow.lean`).

- Batch 48 (the branch rules, Rust and groundwork; the proofs are the next batch) Rust: `block` returns `Step<Vec<NodeId>>` (`block_indented`, else `simple_stmts`; `invalid_block` skipped), `else_block` the block's list (forced `:` through `forced`), `decorators` a `Vec<NodeId>` of expressions (`repeat_decorator`, `decorator`), `if_stmt` and `elif_stmt` share `if_chain` (`branch` parses `kw named_expression ':' block` once, `finish_if` builds the node), `while_stmt` uses `branch` and `finish_while`; `compound_stmt` has the eight alternatives as helpers `compound_function_def`, `compound_if`, `compound_class_def`, `compound_with`, `compound_for`, `compound_try`, `compound_while` (the lookaheads) and `parse_match_stmt`; it returns a `NodeId` (statement wraps it in a list), the stubs `function_def`, `class_def`, `with_stmt`, `for_stmt`, `try_stmt` and `match_stmt` are called, so `def`, `class`, `with`, `for`, `try` and `match` do not parse yet. `action.rs` gained `finish_solid`, `parser.rs` `forced`. Depth (debug, smallest stack on a spawned thread, deepest accepted input): 99 nested `if` (lexer limit) 487 KiB, 99 nested `while` 455, nested `if`/`else` 455, nested `if`/`elif` 566, an `elif` chain of 771 links 726 (about 0.9 KiB a link), `if (((x))):` 38 parentheses 870, `while` the same, a body `y = (((x)))` 39 parentheses 870, 38 under 4 nested `if` 870, 90 nested `if` then 16 parentheses 790 (60 nested, 24 parentheses: 822), 90 nested `if` then `x < (x < ...` 14 levels 790 and `x | (...` 16 levels 806, 60 nested and 23 binary levels 838: all under 1024 KiB, so `MAX_DEPTH` stays 800 and plain parentheses stay at 38; `deepest_accepted_branch_chains_fit_a_default_thread` in `parser.rs` pins them. Time, release (debug): 90 nested `if` with an error at the end 128 us (1.1 ms), 20 nested 100 us, an `if` followed by 5000 statements 4.3 ms (36 ms), an `if` with a 5000-statement block 4.0 ms (37 ms), 5000 sibling `if` 7.6 ms (68 ms), an `elif` chain of 700 1.2 ms (9 ms): linear. Fixtures: 58 under `resources/ast/branch`, 33 under `resources/reject/branch`; `tests/branch_rules.rs` (12 tests: node ranges end at the last statement, `elif` as the single `orelse` statement, the forced colon, decorators). The compound statements other than `if` and `while` are stubs, so no fixture holds one, and decorators are only tested with `parse_rule`. A differential run of 4300 random programs (nests of `if`/`elif`/`else`/`while`, one-line and block bodies, comments, blank lines, dedents to several levels, tabs or spaces, a missing final newline, and mutations that delete or insert tokens) against `ast.parse` found no difference in acceptance or in the tree with its ranges. Lean groundwork: `Rule.written` and `spineAction` arms, `Node.ifStmt` and `Node.whileStmt` (test, body, orelse, span), `compoundStmtAction`, `blockAction`, `decoratorsAction`, `ifStmtAction` (also for `elif_stmt`), `elseBlockAction` and `whileStmtAction`, `meaning` arms for `If` and `While` in `Bridge.lean`, ranks in `Step.lean` (`block` 48, `compound_stmt` 47, the branch rules and the stubs `function_def`, `class_def`, `with_stmt`, `for_stmt`, `try_stmt`, `match_stmt` 46, `decorators` 45), `Spec/Examples.lean` (the `If` example now uses the real rule, two more examples and a refused `else` without a colon). `lean/Proofs/Parser/Forced.lean` holds `SQ_forced`, `lift_forced`, `forced_miss` and `forced_miss_agree`, the specification side of the forced token. The proofs are Batch 49.
- Batch 49 (proofs of the branch rules): 19 new files in `lean/Proofs/Parser`, 3018 lines (`StmtBase`
  71, `Forced` 45, `BranchSpec` 171, `BranchFinish` 227, `BranchBase` 254, `BranchTotal` 312,
  `TopA` 48, `Block` 222, `ElseBlock` 210, `DecoratorLoop` 200, `DecoratorStep` 128,
  `DecoratorsRule` 132, `WhileRule` 117, `WhileAlt` 131, `IfAlt` 50, `IfChain` 169, `IfRule` 51,
  `CompoundAlt` 480, `Assembly` +57), each module building in 2 to 8 s alone (`lake env lean`,
  imports included): `BranchTotal` 8, `CompoundAlt` 8, `Assembly` 7, `Block` 6. Design: the three
  rules that may end on a `Dedent` (`if_stmt`, `elif_stmt`, `while_stmt`) and `compound_stmt` use
  `StmtSpec`, whose `StmtEnd` says the match does not end right after `EndOfFile` where `RuleSpec`'s
  `Solid` says it does not end after any layout token; the combinators of `RuleSpec` alternatives
  were copied for it (`StmtBase`: `AltSpecS`, `RawSpecS`, `raw_of_altS`, `last_specS`,
  `desc_stmt_step`; `CompoundAlt`: `ref_altS`, `pass_altS`, `orElse_specS`, `altChain_specS`,
  `guard_pred_altS`, with the guards `guard1`, `guard2` and `guard3` for `&tok` and `&(a | b | c)`
  and one equation per Rust helper `compound_*`). `finish_solid` (`BranchFinish`) is the one
  place where a node's range is the last solid token (`Spec.extra`) rather than `end - 1`;
  `finish` and every proof about it are unchanged. `forced_spec` (`BranchBase`) is the Rust side
  of the forced `:` of `else_block` and `Forced` the specification side. Totality: the second
  mutual block of 15 functions has its own structure `AllD2` and induction (`BranchTotal`, helper
  lemmas in `BranchBase`), which takes the first block's `AllD` (268 functions) as a hypothesis;
  the part of `Top.lean` that the two share moved to `TopA`, so `Top.lean` shrank. `block` is not
  memoised in Rust, so `MemoSolid` and the memo entries are
  unchanged. Mutual blocks: 268 functions and 15. `make translate` and the Lean build
  were green before the proofs; the build of all three libraries took 8 s with everything cached.
- Batch 51 (proofs of the loop and try rules, the whole `loop_try` group): Rust `compound.rs` +604 -40 and
  `parser.rs` +114 -1 (718 added, 41 removed with the one-line `dispatch.rs` change), `tests/loop_try_rules.rs` 489
  lines, 86 fixtures under `resources/ast/loop_try` and 54 under `resources/reject/loop_try`. Generated Lean:
  `Funs.lean` 24452 to 25812 lines, `Types.lean` 1346 (+40 -4 lines); the second `mutual` block 15 to 41
  functions (605 to 1656 lines), the first 270. Hand-written Lean: 44 new files in `lean/Proofs/Parser`, 6028
  lines (`LoopTryBase`, `LoopTryHelpers`, `LoopTryTotal` 321, `ForStmt*` and `ForStmtRule`, `WithItem*`,
  `WithStmt*`, `TryStmt*`, `Except*`, `HandlerBody`, `FinallyBlock`), and 286 added and 301 removed lines in
  existing Lean (`Assembly` +57, `BranchTotal` +49 -185, `Top` +1 -33, `Bridge` +24 -19, `Actions` +88 -2,
  `Examples` +35, `Spine` +8 -2, `Total` +11 -2, `TotalBase` +8, `StubsAgree` -9). `TailPost` of `TryStmtTail`
  clashed with a name of `LambdaParamsTail` and is `TryTailPost`. Builds: `SeedbedPython.Funs` 91 s alone,
  `Spec.Examples` 61 s alone, `Proofs.Parser.Assembly` 10 s wall (`lake env lean`, imports built);
  `lake build --wfail Spec Proofs SeedbedPython` after the Assembly change, 102 s wall;
  `make verify` with everything built, 17 s wall.

- Batch 52 (the parameter rules `params`, `parameters`, `slash_no_default`, `slash_with_default`, `star_etc`, `kwds`, `param_no_default`, `param_no_default_star_annotation`, `param_with_default`, `param_maybe_default`, `param`, `param_star_annotation`, `annotation`, `star_annotation`, Rust, groundwork and proofs): Rust `parser/parameter.rs` (628 lines added, 76 removed, 695 in all) with `tests/parameter_rules.rs` (305 lines: positional-only, defaults, `*args` with an annotation, `*Ts`, keyword-only, `**kwargs`, refusals); `default` was already written and proved in Batch 36 and 37. `function_def` is still a stub, so no fixture holds a `def`, and the rules are checked through `parse_rule`. These functions are not on a recursion cycle yet (nothing in the mutual blocks calls them), so the two `mutual` blocks stay at 270 and 41 `partial_fixpoint` definitions (11065 and 1661 lines) and `partial_fixpoint` in `Funs.lean` goes from 366 to 369; `make translate` gives no external function and no `axiom`, `Funs.lean` 25829 to 27146 lines, `Types.lean` 1346 to 1379. `function_def_raw` will join a cycle with `block`, and then `MAX_DEPTH` needs a new measurement. Lean groundwork: `Rule.written` arms for the fourteen rules, `Node.arg` takes the annotation (`Option Node`) and `Means` checks it, the actions `paramSlashNoDefaultAction`, `paramSlashWithDefaultAction`, `starEtcAction`, `paramNoDefaultAction` (also for `param_no_default_star_annotation`), `paramWithDefaultAction`, `paramMaybeDefaultAction`, `paramAction`, `paramStarAnnotationAction` and `annotationAction` (also for `star_annotation`), the lambda actions reused for `params`, `parameters` and `kwds`, ranks 36 to 32 and 21 in `Step.lean`. Proofs: `parse_params_spec` and the thirteen others are fields of `AllSpec` and left `pending_proofs.txt` (47 names, as many as `pending_functions.txt`); `StubsAgree` is unchanged (none of the fourteen was a field, and the rules call only written rules); `ListSpec` for `slash_no_default`, `SpecG` for `slash_with_default`, `star_etc`, `param_with_default` and `param_maybe_default`, `RuleSpec` for the rest. 37 new files in `lean/Proofs/Parser`, 5215 lines: 35 `Param*.lean`, `ParameterTotal.lean` (440) and `LambdaFam.lean` (98), none of the others over 275 lines. Design: the def and lambda families share one generic proof. `FollowKit` (`ParamFollow.lean`) abstracts the follow of a parameter (`','` then the rest, or `&')'` for def, `&':'` for lambda) and `ParamFam` (`ParamFam.lean`, extending `NoDefaultFam`: the kit, the Rust and spec bodies of the three rules, the parameter rule and the two follows) gives `noDefault_step`, `with_step` and `maybe_step` once; `paramFam` (`ParamDefRules.lean`, the three def rules, with `paramStarNoDefaultFam` for the star-annotation variant) and `lambdaFam` (`LambdaFam.lean`) are its two instances, so the lambda proofs of Batch 37 were moved onto it rather than re-derived: eight lambda files shrank and `LambdaMaybeAlt` and `LambdaMaybeThen` went, 640 lines net. `slash_no_default` and `slash_with_default` have the same two-instance structure (`ParamSlashNDFam`, `ParamSlashWDFam`). Duplication left: `params` and `parameters` (`ParamParams*.lean`, `dp_` names, 1083 lines in ten files) re-prove the five alternatives of `lambda_parameters` for the def names, about 1100 near-duplicate lines, because the alternatives mention the rule names and `RuleFn`s directly instead of going through a family; `star_etc` (`ParamStar*.lean`) likewise. Known differences: duplicate parameter names (see Known differences from pegen). Builds: `SeedbedPython.Funs` 93 s alone (machine under load), `Spec.Examples` 62 s, `lake build --wfail` of the three libraries with the rest built 64 s.
