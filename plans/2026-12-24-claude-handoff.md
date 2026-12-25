# Seedbed handoff — 2026-12-24

This is a work-in-progress integration checkpoint, not a release or a claim of full formal verification. The existing Python rules and validation gates remain enabled. Continue from main rather than restarting the three experiments.

## Integrated checkpoints

- Rust/Lean TypeScript: `4900a996784eb1ee1172eef1d906f166961450ac`. The last fully verified branch checkpoint was `671a35004189104a17193ae1c5a3e4c2d3a41658`. The earlier branch run reported 941 Rust unit tests passing, 623 grammar alternatives and 17 file operations verified, and 137 of 334 syntax checks implemented and matched across 3,097 files. The latest translation succeeded (Spark translate155); its generated Lean was imported by verified hash and matching Rust tree. The prior verify254 had Lean proof and translation failures; rerun the latest verification, not the earlier receipt. Follow `plans/2026-12-23-typescript-specification.md`.
- Rattle TypeScript: `0d6eb9cdb9977ab73eb5ee14431bf3f13c844866`. Branch hook passed on Spark; 317 implementation functions have totality checks and postconditions, 30 compiler grammar links and 11 helper projections tracked. Latest tuple proof focused checks passed; parser-return connections and remaining 44 differential probe differences need work. See `rattle/typescript/README.md` and `rattle/typescript/CONTRACTS.md`. This is not compiler-equivalence proof.
- Rattle Python: the lambda tuple error is fixed. The native contracts now state exact agreement with the extracted parser for `tokenize`, `parse`, `parse_checked` and `parse_rule` with all 199 rules, on every source and token slice. Results on tokenizer output also satisfy the ported theorems about whole files. The proofs assume enough stack and heap. Remaining work: port the eleven Rust optimizations listed under "Rust changes missing from Rattle" in `rattle/README.md`, extract and verify again, then repeat the output comparisons and matched benchmarks, including the full 1,870-file corpus.

## Integration validation

- All three original heads and the staged WIP snapshot are ancestors of the integration tree.
- Resolved conflicts in AGENTS.md, Cargo.lock, Makefile, Rattle README and generated Python Lean. Existing Python rule checks, TS verification and both generated-file check sets are retained.
- Python Lean regenerated on Spark from the merged Python Rust source; translation exited 0.
- Spark: cargo metadata --locked --offline --format-version 1 --no-deps passed; cargo fmt --all --check passed.
- Spark: 346 Python model unit tests passed (test_native_model.py) with pinned CPython 3.14.10.
- Git diff whitespace check passed. Full combined make check, Lean proofs, AnTT proofs, corpus/benchmark verification and release checks are still pending. Merge commits were created as WIP without the full pre-commit suite; hook configuration was not changed.

## Resume

1. Confirm main's exact revision and read AGENTS.md, then run relevant checks using isolated Spark/Bastion workspaces. Avoid changing generated Lean manually.
2. Port the remaining Rust optimizations to Rattle Python and finish the TypeScript Lean verification gaps. Continue the Rattle TypeScript parser-return connections and oracle differences.
3. Run full combined verification before calling the project ready or publishing a release. Keep small commits, and avoid more overlapping sessions.
