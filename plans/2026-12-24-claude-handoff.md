# Seedbed handoff — 2026-12-24

This is a work-in-progress integration checkpoint, not a release or a claim of full formal verification. The existing Python rules and validation gates remain enabled. Continue from main rather than restarting the three experiments.

## Integrated checkpoints

- Rust/Lean TypeScript: `4900a996784eb1ee1172eef1d906f166961450ac`. The last fully verified branch checkpoint was `671a35004189104a17193ae1c5a3e4c2d3a41658`. The earlier branch run reported 941 Rust unit tests passing, 623 grammar alternatives and 17 file operations verified, and 137 of 334 syntax checks implemented and matched across 3,097 files. The latest translation succeeded (Spark translate155); its generated Lean was imported by verified hash and matching Rust tree. The prior verify254 had Lean proof and translation failures; rerun the latest verification, not the earlier receipt. Follow `plans/2026-12-23-typescript-specification.md`.
- Rattle TypeScript: `0d6eb9cdb9977ab73eb5ee14431bf3f13c844866`. Branch hook passed on Spark; 317 implementation functions have totality checks and postconditions, 30 compiler grammar links and 11 helper projections tracked. Latest tuple proof focused checks passed; parser-return connections and remaining 44 differential probe differences need work. See `rattle/typescript/README.md` and `rattle/typescript/CONTRACTS.md`. This is not compiler-equivalence proof.
- Rattle Python: the lambda tuple error is fixed. The native contracts now state exact agreement with the extracted parser for `tokenize`, `parse`, `parse_checked` and `parse_rule` with all 199 rules, on every source and token slice. Results on tokenizer output also satisfy the ported theorems about whole files. The proofs assume enough stack and heap. The eleven later Rust optimizations are ported and every contract is proved again on the new code. See "Rust and Rattle at the same revision" in `rattle/README.md`. Remaining work: train a new Rattle profile on the ported library and repeat the matched benchmarks.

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
- The next batch adds the last 43 checks (334 of 334), all for regular expressions. `full_check_read_spec` now states agreement with `Full.parseChecked` instead of a filtered list. All three pending ledgers are empty.
- `Full.parseChecked` is reached through `full::checked::read`. The crate's `parse` and `parse_checked` still use the initial grammar.
- The proofs assume `U32.max < Usize.max`. Depth, traversal, arena and token limits still produce explicit resource errors.
- The proofs relate Rust to the Lean specification. Agreement of that specification with the TypeScript compiler is tested on fixtures and probes, not proved.
- Corpus runs, stress tests and release benchmarks for TypeScript have not been done.

## Resume

1. Confirm main's exact revision and read AGENTS.md, then run relevant checks using isolated Spark/Bastion workspaces. Avoid changing generated Lean manually.
2. Retrain the Rattle Python profile and repeat its benchmarks. Finish the TypeScript Lean verification gaps. Continue the Rattle TypeScript parser-return connections and oracle differences.
3. Run full combined verification before calling the project ready or publishing a release. Keep small commits, and avoid more overlapping sessions.
