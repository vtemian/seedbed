# JavaScript and JSX coverage

Follow the [roadmap](2026-12-29-javascript-roadmap.md). The columns distinguish
the Lean definition, the Rust operation, proof of its Charon and Aeneas translation,
and executable evidence. An open cell has no JavaScript evidence yet. Existing
TypeScript coverage alone does not close it.

| Area | Specified | Rust | Translation proof | Tested |
|---|---|---|---|---|
| Filename suffix | `FileKind.ofName` | Open | Open | Eight Lean examples |
| Script or Module | `FileKind.sourceType` | Open | Open | Both defaults for all four kinds in `module_iff` |
| JSX scanner mode | `FileKind.scannerMode` | Open | Open | All four kinds in `jsx_iff` |
| Expression angles and JSX type arguments | Open | Open | Open | Open |
| Annotations and type-only imports | Open | Open | Open | Open |
| Other TypeScript exclusions | Open | Open | Open | Open |
| Lexical goals and Annex B | Open | Open | Open | Open |
| Expressions, patterns and JSX | Open | Open | Open | Open |
| Statements, functions and classes | Open | Open | Open | Open |
| File, modules, await and EOF | Open | Open | Open | Open |
| Early errors and diagnostic order | Open | Open | Open | Open |
| Resource limits and whole-file preservation | Open | Open | Open | Open |

## Proof boundary

[FileKind.lean](../lean/Spec/TypeScript/JavaScript/FileKind.lean) proves
`FileKind.disjoint` for every Lean string. If the JavaScript classifier accepts
the path, the existing TypeScript classifier returns `none`. The two classifiers
use the same path normalization and basename. The final three characters of every
JavaScript suffix include `j`. No TypeScript suffix has this property.
This result concerns filenames only. Parser preservation remains open.

## External evidence still needed

Track test262 outcomes by goal, compiler comparisons by version and phase,
project results by corpus revision and benchmarks by host and build profile.
No JavaScript corpus, compiler parity or performance result is claimed yet.
