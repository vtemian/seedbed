# Packed Python in Rust and Lean

The original reference is [032e901c](https://github.com/vtemian/seedbed/commit/032e901c01e9d22a8f0d283a73636ca0d2176f73).
From [b6000b4d](https://github.com/vtemian/seedbed/commit/b6000b4de0aef8997a6b32e96c7763551d7b27b0)
compare with its upstream parent [c55d3e27](https://github.com/vtemian/seedbed/commit/c55d3e2711b70cf04499215b8298cc98fb95eab6).
The [coverage report](2026-12-29-python-packed-coverage.md) tracks which
claims have evidence. A smaller row alone does not establish a saving.
Measure the number of promoted rows, the space retained between files and
the cost of decoding on the path consumers use.

## What must stay observable

* Keep `tokenize`, `parse`, `parse_rule`, `check` and `parse_checked`. Keep
  `Token.range`, the public vectors in `Tree` and the references returned
  by `seedbed_python_ast::Ast`. Callers can supply tokens and trees that
  the lexer and parser would never produce.
* Preserve trivia, every byte offset, order, end position, node ID, list,
  error variant and error priority. Distinguish the raw parse from the
  checked result. Retain all 199 grammar rules and the seven checks in
  `Spec.check`, including `invalidField`.
* Preserve the budget charged at each descent, speculative writes, memo
  seeds, the upstream depth limit and existing size errors. Upstream
  raised the limit from 800 to 1,200 in `f13052c1`. An offset
  beyond 32 bits must survive. Do not rely on ordered spans for arbitrary
  supplied tokens or on equal ranges for caller-constructed nodes.
* Keep the independent Lean specifications and theorem inventory. The
  generated model must come from the Rust under review. Existing file
  agreement alone leaves some errors and offsets unconstrained. Prove
  exact read and state transitions where the representation changes and
  compare raw results, including errors, in addition to the grammar proofs.

## Checkpoints

1. Freeze an ordinary release and profile stage costs, heap use and
   representation sizes. Keep project and standard library input manifests
   separate from the training set.
2. Reduce number lookahead at separators. Compare all following bytes,
   keyword exceptions, malformed numbers and remaining-input boundaries.
   Prove the same lexical end and error through `end_of_number_eq`.
3. Decouple logical memo rows from the physical layout. Use the existing
   read and write contracts as the boundary with the grammar proofs.
   Pack primary and expression into two 32-bit codes, with a relative
   length and a full row for exceptions. Prove promotion preserves **all**
   14 logical entries before the selected write. Add bitwise OR sharing
   only when the complete answer agrees. Exercise collisions, overwrites,
   misses, high IDs, long spans and neighboring rows.
4. Pack tokens into 12-byte rows. Check both endpoints and retain
   full-width exceptional ranges.
   [beef1d2f](https://github.com/vtemian/seedbed/commit/beef1d2fa994e662667bf4593725e10453366356)
   verifies storage for the unfiltered stream.
   [ece41c4a](https://github.com/vtemian/seedbed/commit/ece41c4a9bc77fb461726c4f8147f757ec4a4089)
   emits rows directly and proves exact agreement after decoding.
   [993d6d92](https://github.com/vtemian/seedbed/commit/993d6d92bb3f60779c3248ee0798b8fa8fa7cfac)
   proves exact parser and check results after trivia removal.
   [4a98c9f0](https://github.com/vtemian/seedbed/commit/4a98c9f0bbb8f0a74ef38a9b286760fa8d2fc422)
   connects the packed stream to the checked parser. The parser owns
   a full-width significant-token vector and returns it for the checks.
   Next investigate dropping trivia during lexing for callers that only
   need the checked tree and total token count. Preserve opener indices,
   size checks and the first lexical error even if the prefix would fail
   to parse. Keep ordinary tokenization for callers that need trivia.
5. Add a 32-byte common node representation. Preserve complete uncommon
   nodes, distinct spans and optional metadata in wide storage. Prove
   append, lookup, stable earlier reads, all sequence vectors, root and
   pattern tracking against the full tree. Offer compact results without
   forcing existing consumers to expand a second tree.
6. Reuse token, memo, opener, tree and list allocations across files.
   Prove reset from arbitrary prior contents, including partial state on
   each error path. Exercise big/small alternation, repeated malformed
   files, empty files and success after lexical, parse and check failures.
   Include buffer destruction and evaluate a retention limit.
7. Measure blocks of ASCII name characters, keyword selection, runs of
   spaces, bracket handling, numbers and string bodies. Prove exact exits
   into the ordinary scanner at a separator, Unicode, interpolation,
   ambiguity or a short tail. Check NUL, BOM, CRLF and truncated UTF-8.
   [093241fb](https://github.com/vtemian/seedbed/commit/093241fbf7ab0e8612d066a71c1b54b033cb66c9)
   verifies direct dispatch for seven common punctuation bytes in both
   lexer modes. The first ASCII name block trials left the original
   scanner in place. Measure longer runs in comments and spaces next.
8. Compare cached primary suffix dispatch, binary precedence descent,
   generator and slice probes, positional and keyword gathers, statement
   dispatch and assignment lookahead. Check budgets including zero,
   chained assignments, walruses, decorators and soft keywords. Each
   shortcut must preserve the state later alternatives can observe.
9. Derive a sufficient condition for passing the token checks while lexing.
   Keep the ordered retry for uncertain inputs, full checks on supplied
   tokens, future imports and reachable pattern checks. Test competing
   errors, Unicode aliases, debug fields, escapes and digit limits.
10. Compose results at public boundaries and compare with the frozen
    implementation and CPython 3.14.10. Repeat the matrix on the integration
    candidate. Retain the verified standard path where a change regresses.

Split these checkpoints further at independently verifiable interfaces.
Keep each behavior change with its tests, translation and proofs. Run
the repository hook on the exact staged tree and verify the resulting
commit before the next change. Keep Rattle independent of production.

The optional linked Rattle proof replay uses the original memo fields
and lexer. [88ae7d2c](https://github.com/vtemian/seedbed/commit/88ae7d2c00f03dd20ea37cc2a14e319421932511)
prepares a matching standard reference, checks the packed Rust export
separately and compares the required statements. Keep the grammar,
source inventories and native witness checks intact. The harness tests
and source comparisons have passed on Spark. Run the full optional
replay when an eligible x86-64 slot is available.

## Measurement protocol

Use the CPython 3.14.10 `Lib` tree and the five revisions and Python
inventory hashes in [projects.py](../tools/perf/projects.py). Record the
rejections of each parser before selecting their common inputs. Include
the intentional Django syntax error in qualification only. Compare exact
token and tree dumps separately from the timed workload.

Use the same native host, CPU, file order, input buffer policy, driver
scope and training policy within each comparison. Start with untrained
release builds. For trained runs freeze sorted top-level `tools/*.py`
outside all six evaluation sets. Record hashes of inputs and executables.
Run Rust and Ruff on ARM64. Include both Rattle variants only in a separate
matched native x86-64 comparison on a quiet worker with sufficient reserve.

Run a warmup and rotate fresh processes over complete cycles for path,
reverse path, largest first, smallest first, alternating extremes and
rank-based shuffles with published seeds. Exclude file I/O. Time
tokenization, parsing, checks and destruction including final buffers.
Report per-corpus medians, spread, paired changes, MB/s, peak process
RSS, allocated bytes and blocks, executable size and proof cost. Separate
profiling from timing and report driver overhead. Compare the candidate
with its predecessor and with the base. The goal is at least 20% lower
elapsed time (25% higher throughput at fixed bytes) and less memory.

The reference experiments are [storage](https://github.com/vtemian/seedbed/pull/14),
[dispatch](https://github.com/vtemian/seedbed/pull/18) and
[sharing and probes](https://github.com/vtemian/seedbed/pull/30).
Their generated optimizations have differential tests. Each Rust change
needs its own evidence against the translated functions.
