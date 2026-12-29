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
| Expression angles and JSX type arguments | Open | Open | Open | Open |
| Annotations and type-only imports | Open | Open | Open | Open |
| Other TypeScript exclusions | Open | Open | Open | Open |
| Lexical goals and Annex B | Open | Open | Open | Open |
| Expressions, patterns and JSX | Open | Open | Open | Open |
| Statements, functions and classes | Open | Open | Open | Open |
| File, modules, await and EOF | Open | Open | Open | Open |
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
Parser preservation remains open.

## External evidence still needed

Track test262 outcomes by goal, compiler comparisons by version and phase,
project results by corpus revision and benchmarks by host and build profile.
No JavaScript corpus, compiler parity or performance result is claimed yet.
