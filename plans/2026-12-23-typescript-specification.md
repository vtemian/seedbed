# TypeScript grammar coverage before Rust expansion

The [grammar plan](2026-12-19-full-typescript-grammar.md) uses two parser stages.
The initial parser is the first verified Rust subset. The full parser is the
executable Lean specification used to judge further Rust changes.

## Counting the inventory

Each [manifest](../crates/seedbed_typescript/grammar/manifest.tsv) row names one
alternative. Count a row once for each listed dialect to get the last column.
The seven file suffixes select a dialect and supply additional context.
Rules can have alternatives in multiple groups, so the final rule count uses
the union of the rule names.

| Group | Rules | Alternatives | Dialect pairs |
|---|---:|---:|---:|
| Scanner | 53 | 268 | 526 |
| Shared syntax | 8 | 12 | 24 |
| Expressions and bindings | 70 | 228 | 454 |
| Statements, functions and classes | 60 | 134 | 268 |
| Types | 61 | 160 | 320 |
| Modules and file operations | 39 | 76 | 152 |
| JSX | 22 | 38 | 38 |
| Source checks | 64 | 334 | 662 |
| All groups | 372 | 1,250 | 2,444 |

Of these, 268 alternatives have lexical bodies, 17 describe file operations and
334 specify later checks. The remaining 631 parser alternatives have 26 shared
bodies, 597 full-only bodies and eight initial-only bodies.
[PhaseCoverage](../lean/Spec/TypeScript/Full/PhaseCoverage.lean) checks that each
alternative belongs to exactly one phase. Its explicit list of initial-only IDs
protects the full parser against accidentally losing a shared alternative.

## What the grammar certificates establish

- [Reach](../lean/Spec/TypeScript/Full/Reach.lean) starts at `statement_list_item`,
  the entry used by each file pass. Of 249 full parser rules, 247 are reachable.
  Lean checks each edge in a spanning tree including references inside probes.
  Restricting the evaluator to those rules preserves the file element reply.
  File assembly adds the `file.elements` and outer `statement_list.items` marks.
  `jsx_self_closing_element` is a direct entry. In a file the opening tag
  consumes the closing slash, so it avoids rereading attributes.
- [Nullable](../lean/Spec/TypeScript/Full/Nullable.lean) supplies a successful
  empty run for all 11 non-strict rules. Every success of a strict rule advances
  the byte position. The grammar's rank check separately bounds recursion at
  the same position.
- [Precedence](../lean/Spec/TypeScript/Full/Precedence.lean) checks the 14 tiers
  from exponentiation to comma against the operand references, suffix branches
  and ranks. The comparison suite also exercises ordered pairs of operators.
- [ScannerCoverage](../lean/Spec/TypeScript/Full/ScannerCoverage.lean) relates
  each supported scanner goal to a consuming edge in a reachable rule and
  checks both file pass contexts. EOF comes from the selected file pass.
  A graph edge alone cannot show that an input satisfies its guards.

## Scope of comparison

The [compiler mappings](../crates/seedbed_typescript/grammar/sources.tsv) record
the upstream function for each inventoried branch. A successful comparison
establishes agreement on a particular input. The coverage counts cannot exclude
an omitted language construct. A newly discovered case needs a source mapping,
a Lean definition or correction and a distinguishing example.

The language includes declaration files, JSX within TSX, JSDoc-style syntax in
ordinary type positions, regex syntax, and source-local restrictions. Separate
work would be required for plain JavaScript and JSX file modes, the language
inside documentation comments, name resolution, assignability, type inference,
declaration merging, JSX component validation, module loading, emit, lint policy,
regex matching, recovery trees and diagnostic wording.

Track divergences in [differences](../crates/seedbed_typescript/resources/differences).
The mixed escape examples preserve intervening literal letters in identifiers
and capture names. This also affects the scanner's interpretation of a possible
BigInt suffix. The comparison tools test the expected result on each side.
