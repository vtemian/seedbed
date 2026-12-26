# Seedbed handoff — 2026-12-24

This is a work-in-progress integration checkpoint, not a release or a claim of full formal verification. The existing Python rules and validation gates remain enabled. Continue from main rather than restarting the three experiments.

## Integrated checkpoints

- Rust/Lean TypeScript: `4900a996784eb1ee1172eef1d906f166961450ac`. The last fully verified branch checkpoint was `671a35004189104a17193ae1c5a3e4c2d3a41658`. The earlier branch run reported 941 Rust unit tests passing, 623 grammar alternatives and 17 file operations verified, and 137 of 334 syntax checks implemented and matched across 3,097 files. The latest translation succeeded (Spark translate155); its generated Lean was imported by verified hash and matching Rust tree. The prior verify254 had Lean proof and translation failures; rerun the latest verification, not the earlier receipt. Follow `plans/2026-12-23-typescript-specification.md`.
- Rattle TypeScript: `0d6eb9cdb9977ab73eb5ee14431bf3f13c844866`. Branch hook passed on Spark; 317 implementation functions have totality checks and postconditions, 30 compiler grammar links and 11 helper projections tracked. Latest tuple proof focused checks passed; parser-return connections and remaining 44 differential probe differences need work. See `rattle/typescript/README.md` and `rattle/typescript/CONTRACTS.md`. This is not compiler-equivalence proof.
- Rattle Python: the lambda tuple error is fixed. The native contracts now state exact agreement with the extracted parser for `tokenize`, `parse`, `parse_checked` and `parse_rule` with all 199 rules, on every source and token slice. Results on tokenizer output also satisfy the ported theorems about whole files. The proofs assume enough stack and heap. The eleven later Rust optimizations are ported and every contract is proved again on the new code. See "Rust and Rattle at the same revision" in `rattle/README.md`. With matching profiles, Rattle takes 1.035 to 1.038 times as long as Rust on the 1,866 accepted files of the full CPython 3.14.10 library, and output matches on all 1,873.

## Integration validation

- All three original heads and the staged WIP snapshot are ancestors of the integration tree.
- Resolved conflicts in AGENTS.md, Cargo.lock, Makefile, Rattle README and generated Python Lean. Existing Python rule checks, TS verification and both generated-file check sets are retained.
- Python Lean regenerated on Spark from the merged Python Rust source; translation exited 0.
- Spark: cargo metadata --locked --offline --format-version 1 --no-deps passed; cargo fmt --all --check passed.
- Spark: 346 Python model unit tests passed (test_native_model.py) with pinned CPython 3.14.10.
- Git diff whitespace check passed. Full combined make check, Lean proofs, AnTT proofs, corpus/benchmark verification and release checks are still pending. Merge commits were created as WIP without the full pre-commit suite; hook configuration was not changed.

## TypeScript progress after the handoff

- Verified baseline: `91a575241` on `claude/typescript-checks`, merged to main as `5164f560a`. It repairs the proofs that did not build at `4900a9967`. The full `make check` hook passed on that branch commit, not on the merge.
- `6ac2c2b4f` added 39 checks (176 of 334): private names, rest and spread patterns, resource contexts, parameter properties, await and yield placement, parameter defaults and variable declarations. The full hook passed on the branch commit. Merged to main as `f1af25ec7`.
- `d281b0a06` added 55 checks (231 of 334): modifiers, member modifiers, module placement, ambient declarations, namespace contents, import clauses and import arguments. The full hook passed on the branch commit. Merged to main as `fbe293e0e`.
- `0289dad13` added 35 checks (266 of 334): `directives`, `strict_names`, `class_private`, `field_check`, `ambient_module_check` and `attribute_check`. The full hook passed on the branch commit. Merged to main as `005e4e09d`; the merge itself was not rechecked.
- `bd3ee1fce` added 25 checks (291 of 334): 10 object, 3 class member and 12 overload checks, with numeric property keys in Rust. The proof found a disagreement on `class C{f();[x](){}}`, where Rust reported a missing implementation and Lean abstained. Rust was corrected. The full hook passed on the branch commit. Merged to main as `1feac6870`; the merge itself was not rechecked.
- `18102b89d` added the last 43 checks (334 of 334), all for regular expressions. The full hook passed on the branch commit. Merged to main as `9e177b1b8`; the merge itself was not rechecked. `full_check_read_spec` now states agreement with `Full.parseChecked` instead of a filtered list. All three pending ledgers are empty.
- `ca3af5801` made the driver remember failed alternatives and proved `full::sufficient_depth`. The full hook passed on the branch commit. Merged to main as `362a8b9ee`.
- `a9f750005` added 18 checks (352 in all). The full hook passed on the branch commit, which includes `362a8b9ee`. Merged to main as `3213e2af9`; the merge itself was not rechecked.
- `1ecd73950` made the parser keep the first token of each rule, so it no longer scans each token about 11 times. The full hook passed on the commit, which covers the merge `3213e2af9`. It is on main.
- `71f4d4c70` reads each node header once in the checks. The full hook passed on the branch commit.
- `fa25fa2f0` keeps a list of sibling name fingerprints per nesting level for the overload check. The answers and the Lean specification do not change. The full hook and `make ts-grammar` passed on the commit. Its first merge to main, `a90cf39d0`, dropped `ffdc39b4a` by mistake and was undone by `9894b9a4b`. The change was then merged again on top of the rules work.
- `Full.parseChecked` is reached through `full::checked::read`. The crate's `parse` and `parse_checked` still use the initial grammar.
- The proofs assume `U32.max < Usize.max`. Depth, traversal, arena and token limits still produce explicit resource errors.
- The proofs relate Rust to the Lean specification. Agreement of that specification with the TypeScript compiler is tested on fixtures and probes, not proved.

## TypeScript corpus, stress and speed results

Measured on 2026-12-25 on Spark (ARM64, 20 cores) against `tests/cases` and `src` of TypeScript v6.0.3 (`050880ce59e30b356b686bd3144efe24f875ebc8`).

- All 709 files in `src` are accepted.
- `tests/cases` gives 23,388 files after splitting. Rust and the compiler agree on syntax acceptance in all of them. 22 files differ in the later checks, three of them because the compiler itself fails. The comparison looks at the first Rust check and at grammar errors in files Rust accepts, so a file Rust refuses can hide another missing check.
- One valid program was refused: `declare namespace M { function f(); export function f(); }`. `exportContext` in `CheckOverload.lean` now treats ambient declarations as exported when their container has no export declaration or assignment.
- 18 more checks (352 in all) cover computed names (TS1164 to TS1170), TS1042 on object accessors, TS1120, TS1156 on type aliases and interfaces, TS1183 on accessors in types, TS1191, TS1197, TS1200, TS1211, TS1313, TS1355 and TS18016 on type members. Still missing: TS1061, TS1066, TS1117, TS1196, TS1300 and TS1320, one TS18016 in a decorator, and TS1355 on a property or element access. Most of them need types, symbols or constant evaluation. `index_check.result` reports in three files where the compiler reports a different error on the parameter.
- Two checks report where the compiler reports an earlier modifier error instead: `import_clause_check.declare` on `declare export import` and `variable_context.unblocked` on `if (x) export const y = 1`. Inside `with`, which the compiler does not check, Rust still reports.
- Nested `a ? (b = c) : d` used to take exponential time and memory. The driver now remembers failed arrow functions, methods, mapped types and type argument lists, with proofs. `tests/cases/compiler/parsingDeepParenthensizedExpression.ts` (9 KB) went from 438 s to 0.25 s. The table needs the depth from `full::sufficient_depth`.
- Of 3,005 nested shapes compared at 12 and 24 levels, 508 grew more than twelvefold before the table and 28 do now. Most of them put `({b = ...}) => 1` or `({[...]: 1})` inside a type or type argument, for example `f<({b = f<...>(1)}) => 1>(1)`. There a successful lookahead is parsed again, which the table does not remember. They grow by about 1.4 times a level.
- `a < a < ...` grows quadratically: 320 operands take 0.3 s. The other 17 nesting shapes tried grow about linearly.
- Release build without PGO on `src` (21.27 MB, best of 7): parsing 2557 ms, checks 1868 ms, both 4426 ms, with a load average of about 2 over one minute and 7 over fifteen. `ts.createSourceFile` takes 415 ms, so parsing alone is about 6.2 times slower than the compiler's parser. Before `71f4d4c70` and the sibling lists, the checks took 3809 ms. Before the parser kept the first token of each rule, parsing took 3616 ms and both 7426 ms.
- A profile taken before these two changes put 37% of the check time in reading node headers and 24% in comparing names in `overload_check`. No profile has been taken since.
- With names that share a prefix, a class with 8,000 methods now takes 0.90 s and one with 1,000 takes 0.022 s. A file with 8,000 functions takes 0.11 s. These times are for parsing and checks on Spark. Methods still grow about 3.7 times per doubling at the top of that range.
- Two shapes remain clearly quadratic in `overload_check`. For each ambient function at file or module level, `reexports` scans all siblings: 8,000 `declare function` lines take 0.91 s. A member without a readable name, such as a computed one, is compared with every other such member: a class with 8,000 of them takes 1.1 s.

## Resume

1. Confirm main's exact revision and read AGENTS.md, then run relevant checks using isolated Spark/Bastion workspaces. Avoid changing generated Lean manually.
2. Finish the TypeScript Lean verification gaps. Continue the Rattle TypeScript parser-return connections and oracle differences.
3. Run full combined verification before calling the project ready or publishing a release. Keep small commits, and avoid more overlapping sessions.
