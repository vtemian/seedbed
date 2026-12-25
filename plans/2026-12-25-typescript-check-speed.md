# Halve the cost of the TypeScript syntax checks

**Goal:** the 352 TypeScript checks run about twice as fast, and long lists of functions no longer take tens of seconds, with every proof still complete.

**Approach:** read each node's header once and pass it to the 51 checks that now read it themselves. Then keep a short list of sibling names per nesting level, so the overload check compares names in full only when their fingerprints match. The answers and the Lean specification do not change.

**Tech stack:** Rust 1.96 (`no_std`, verified subset), Charon and Aeneas, Lean 4.36, Python 3.14 generators, Node 26.13.1. Heavy work runs on Spark.

## What the prototype already showed

I built both Rust changes in a throwaway copy on Spark. The repo is untouched.

- Checks on the compiler's 709 source files (best of 5): 3737 ms now, 2807 to 2834 ms with step 1, 1793 to 1914 ms with both. Parsing stays at about 2.6 s.
- 8,000 functions in one file: about 37 s with step 1 alone, 0.11 s with both. 8,000 methods in one class: 0.92 s with both. 2,000 methods: 2.2 s before, 0.07 s after.
- The first answer is identical on all 709 files. Clippy on all targets and the crate's tests pass after each step.
- Aeneas translated the combined code with no `axiom`. One later edit to the level index (`depth - 1`) passed clippy and tests but was not translated again.
- **Not tried:** the Lean proofs. They are the main risk and most of the work.

## Not in this plan

- Parsing speed (about 6 times slower than TypeScript's parser) and the 28 nested shapes that grow about 1.4 times per level. Neither has a tested design yet.
- `parse` and `parse_checked` still use the initial grammar. Changing them changes the public API.
- The 22 corpus differences. Most need types or symbols.
- Other checks that scan siblings, such as private names and object keys. They can still take quadratic time.

## Rules for whoever runs this

- Work in `/Users/whitemonk/projects/ai/seedbed-typescript` (branch `claude/typescript-checks`, base `1ecd73950d782c033c56fe5ed3801b9108fe58cf`). Fetch first. If `origin/main` has moved, merge it before Batch 1.
- Own only `crates/seedbed_typescript`, `lean/SeedbedTypeScript`, `lean/Spec/TypeScript`, `lean/Proofs/TypeScript`, `tools/typescript`, this plan and the handoff. The untracked `rattle/linked/*.antt` files there are leftovers: never stage them, and never use `git add -A` in the laptop worktree.
- Never edit `lean/SeedbedTypeScript` by hand. Never add `sorry`, `axiom`, `admit`, `native_decide`, `omega`, `set_option` or a comment. Do not change `lean/Spec`.
- Spark workspace: `W=agent-workspaces/seedbed-ts-claude-947a04`, reached with `ssh -n spark`. `gen` is the working copy and `repo` the commit clone. `./rungen <name> "<cmd>"` runs in `gen`, `./run` in `repo`. Logs and exit codes are `logs/<name>.log` and `logs/<name>.exit`. Stop only processes from this workspace.
- Every commit in `repo` runs the full `make check` hook, about 20 minutes. Never bypass it. A tree with broken proofs cannot be committed, so there are two commits: after Batch 2 and after Batch 6. Other batches hand over their files uncommitted.
- `/ship-it` runs the full quality gate once per merge, right before it. For this repo that gate is the hook plus `make ts-grammar`.

## Batches

- **Batch 1, `model: sonnet`:** pass the header, Rust. Files: `crates/seedbed_typescript/**`.
- **Batch 2, `model: opus`:** proofs for Batch 1, first commit. Files: `tools/typescript/check_choices/plans.py`, `lean/**/TypeScript`.
- **Batch 3, `model: sonnet`:** sibling lists, Rust. Files: `crates/seedbed_typescript/**`.
- **Batch 4, `model: opus`:** proofs of the lists. Files: `lean/Proofs/TypeScript/Check/{PropertyName,FullOverload*,FullChoiceOverloadCheckBody}.lean`.
- **Batch 5, `model: opus`:** proofs of the walk. Files: `lean/Proofs/TypeScript/Parser/FullCheck*.lean`, `Check/FullModuleHits.lean`, `Coverage.lean`, `plans.py`.
- **Batch 6, `model: sonnet`:** measurements, handoff, second commit and merge.

Order: 1, 2, 3, then 4 and 5, then 6. Batch 5 can start beside Batch 4 from the statements in Task 4.2, but its last build needs Batch 4.

## Batch 1: pass the header (Rust)

**Task 1.1. Setup.** Copy this file to `plans/2026-12-25-typescript-check-speed.md` in the worktree. Save Appendix A as `/tmp/ts-speed/pass_header.py`, Appendix B as `/tmp/ts-speed/memo.py` and Appendix C as `/tmp/ts-speed/overload_tests.rs`. Then define the sync used by every later task:

```sh
sync() { cd /Users/whitemonk/projects/ai/seedbed-typescript && rsync -rlpc --delete --exclude node_modules --exclude target --exclude .lake --exclude __pycache__ --include='/crates/' --include='/crates/seedbed_typescript/***' --include='/lean/' --include='/lean/SeedbedTypeScript/***' --include='/lean/Spec/***' --include='/lean/Proofs/***' --include='/lean/lakefile.lean' --include='/tools/***' --include='/Makefile' --include='/AGENTS.md' --include='/plans/***' --exclude='*' ./ spark:$W/gen/; }
```

**Task 1.2. Baseline.** `sync`, build `cargo build --release --locked -p seedbed_typescript --example ts_corpus` in `gen`, and copy the binary to `$W/base_check`. `srcfiles.txt` (709 paths) and `stress.txt` (8 generated files) are already in `$W`. Record both of these. Expect about 3.7 s for checks and a timeout on the stress files:

```sh
./base_check 5 < srcfiles.txt | grep ^rep | awk '{print $2/1e6,$3/1e6,$4/1e6}' | sort -k2 -n | head -1
timeout 60 ./base_check 0 < stress.txt
```

**Task 1.3. Convert.** From the worktree root run `python3 /tmp/ts-speed/pass_header.py crates/seedbed_typescript`. It must print `51` and the function names. It moves `header(file, node)` out of 51 functions into `info: &Header`, adds `Suite::survey`, and updates seven test and example files. `check_objects`, `check_fields`, `check_overload_check`, `check_operator_check`, `check_assignment_target`, `check_control_flow`, `check_labels`, `check_jsx_check` and `check_enum_member_check` keep reading their own header.

**Task 1.4. Prove it in Rust.** `sync`, then run in `gen`. Expect exit 0 and no failures:

```sh
./rungen s1 'cargo fmt -p seedbed_typescript && cargo clippy --locked -p seedbed_typescript --all-targets -- -D warnings && cargo test --locked -p seedbed_typescript'
```

Copy the formatted sources back with `rsync -rlpc spark:$W/gen/crates/seedbed_typescript/ crates/seedbed_typescript/`.

**Task 1.5. Translate.** `./rungen t1 'make translate-ts'` (about 4 minutes), check that `grep -c '^axiom' lean/SeedbedTypeScript/*.lean` gives 0 for both files, and copy `lean/SeedbedTypeScript/` back.

**Hand over:** no commit. The proofs are red until Batch 2.

## Batch 2: proofs for the header (Lean)

**The edit, for every converted function.** The statement gains the header and its relation to the node, and the proof loses the lines that read it. For `check_throw` in `Check/FullFlowThrow.lean`:

```lean
theorem check_throw_using {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    check_throw x h info ⦃ r => r.map specSpan = Full.AbruptCheck.lineBreak.run env ⟨n, path⟩ ⦄ := by
  rw [check_throw, Full.AbruptCheck.lineBreak_run]
  simp only [throwing_eq, hdr.tag, ambient_eq hdr, Std.bind_ok]
```

The removed lines are `apply WP.spec_bind (all.header node)` and `rintro _ ⟨info, rfl, hdr⟩`. Everything below them stays. Always put `info` and `hdr` right after the `At` hypothesis. Six functions no longer use the handle (`_node`), but their statements keep `At`.

**Task 2.1. Generator.** In `tools/typescript/check_choices/plans.py`:

```python
OWN_HEADER = {"object_check", "field_check", "overload_check"}


def contextual_read(group):
    if group.rule == "generator_check":
        return ("(do let method ← check.method_check.check_method_check src file h info s; "
                "check.generator_check.check_generator_check file h info s method)")
    if group.rule in OWN_HEADER:
        return f"check.{group.rule}.{group.fun} src file h s"
    return f"check.{group.rule}.{group.fun} src file h info s"
```

- In `lower`, emit `use crate::parser::full::check_view::{Header, Tag};`, the signature `(file: &SourceFile, node: Handle, info: &Header)` and `if owner(info.tag) {`. The output must equal the `constructor_check/plan.rs` that Batch 1 produced.
- In `contract`, unless the rule is in `OWN_HEADER`, add `{info : check_view.Header} (_ : check_view.HeaderRel info n)` after the `At` hypothesis. The non-contextual form also reads `{group.fun} file h info`.
- In `bridge` and `context_bridge`, add the same binders to the `_using` and `fold_spec` theorems, change `intro … incoming …` to `intro … incoming info hdr …`, pass `hdr` after `incoming`, and drop the two header lines from the `bridge` proof.
- Run `python3 -m unittest discover -s tools/typescript`. If `test_choices.py` expects the old call text, update that text only.

**Task 2.2. Choice bodies.** Apply the edit to `Check/FullChoice<X>Body.lean` for X in: AccessorCheck, AmbientCheck, AmbientModuleCheck, AngleList, AttributeCheck, ClassMemberCheck, ClassPrivate, DecoratorCheck, DynamicName, FormCheck, GeneratorCheck, GenericParameter, HeritageCheck, ImportArgument, ImportClauseCheck, MemberModifier, MethodCheck, ModifierCheck, ModulePlacement, NamespaceCheck, ParameterCheck, ParameterProperty, PredicateCheck, ReceiverCheck, ReservedTypeName, TypeContext, TypeOperatorCheck. Change both `_ready` and `_using`.

**Task 2.3. The other checks.** Apply it in `Check/`: FullDialect, FullDirectives, FullFlowSwitch, FullFlowThrow, FullIndex, FullJSDocTypeCheck, FullLoopHead, FullMeta, FullPrivateName, FullReference, FullStrictNames, FullSuper, FullSuspension (three functions), FullTupleResult, FullVariableList, FullWrite and RegexLiteral. The proofs of `check_rest_pattern`, `check_spread_pattern`, `check_variable_binding` and `check_variable_context` are in FullPattern, FullVariableBinding and FullVariableContext.

**Task 2.4. Joining.**

- `Parser/FullCheckSuite.lean`: `evaluate_spec` takes `hdr`. `ops` reads the header first: `fun h _ best => do match ← check_view.header x h with | some info => evaluate src x h info best | none => ok best`.
- `Parser/FullCheckJoined.lean`: `candidates_spec` and its helpers take `hdr` and pass it to each converted check. Add:

```lean
theorem survey_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) :
    Suite.survey ⟨src, x⟩ h s ⦃ r => ∃ hits, r = some hits ∧
      hits.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄
```

- `grouped` calls `Suite.survey` and merges a `some`. `group_sound` uses `survey_spec`. `run_generates` must still close by `walk_generates`.
- `Parser/FullCheckActive.lean` and `Coverage.lean`: add the two binders to the 51 statements and to `full_check_candidates_spec`. Keep every conclusion word for word.

**Task 2.5. Check.** Run `make ts-generate` in `gen` and copy `lean/Proofs`, `crates` and `tools/typescript` back. Then `./rungen p1 'cd lean && lake build --wfail Proofs'` and `./rungen g1 'make ts-grammar'`. Both must exit 0. Rebuild all proofs after any later proof edit, however small.

**Commit 1.** Paths: `crates/seedbed_typescript`, `lean/SeedbedTypeScript`, `lean/Proofs/TypeScript`, `tools/typescript`, the plan. Message: `Read each TypeScript node header once in the checks`. Steps:

1. In the worktree, `git add` those paths, `git diff --cached --binary > /tmp/ts-speed/c1.patch`, then `git reset -q`.
2. In `repo`, check that it is clean and at the base commit, then `git apply --index` the patch.
3. Run `./run c1 "git commit -q -F ../msgs/speed1.txt"` in the background. Delete any old `logs/c1.exit` first, and wait for a new one.
4. Only on exit 0, fetch the commit into the worktree and push `claude/typescript-checks`. In zsh write `${V}` in refspecs, never `$V:r`.

## Batch 3: sibling lists (Rust)

**Task 3.1. Tests first.** Copy Appendix C to `crates/seedbed_typescript/tests/unit/check/overload_tests.rs` and append this to `src/check/overload_check.rs`:

```rust

#[cfg(test)]
#[path = "../../tests/unit/check/overload_tests.rs"]
mod tests;
```

Run `cargo test --locked -p seedbed_typescript overload_check`. These tests pass before and after, because the answers must not change. They guard against a list from one class being used for another. The failing check is the time on `stress.txt` from Task 1.2.

**Task 3.2. Implement.** Run `python3 /tmp/ts-speed/memo.py` from the worktree root. It stops with an assertion if an anchor is missing. It adds:

- `NodeId::same` and `Handle::same`.
- `Sibling`, `Siblings` and `Progress`. The walk now threads a `Progress` instead of only the best issue.
- `recall`, which builds the list for a parent once per nesting level.
- `select`, which skips a sibling when its fingerprint differs and it cannot be the next one.
- A fallback to the old `gather` when no list is known.

**Task 3.3. Check.** Repeat the command of Task 1.4, build the release example as `$W/memo_check`, and require:

- All eight stress files finish, each under 2 s.
- Checks on `srcfiles.txt` take at most 2.1 s.
- `cmp` finds no difference between `./base_check 0 < srcfiles.txt | cut -f1,3-` and the same for `memo_check`.

**Task 3.4. Translate** as in Task 1.5. **Hand over:** no commit.

## Batch 4: proofs of the lists (Lean)

**Task 4.1. Prints.** In `Check/PropertyName.lean` add `member_print_spec`: for `k.Reads src want`, `member_print src k ⦃ r => r.val = print want.2 + 1 ⦄`. The sum fits because `print` is below 4294967291.

**Task 4.2. The list's meaning.** New file `Check/FullOverloadMemo.lean`, importing `FullOverloadGroup`:

```lean
def mark (bytes : Source) (m : Full.Node) : Nat :=
  if (choose m.kind).isSome && m.kind != .«constructor» then
    ((m.memberKey bytes).map fun k => property_key.print k.2 + 1).getD 0
  else 0

structure Sibling.Rel (bytes : Source) (e : Sibling) (m : Full.Node) : Prop where
  start : e.start.val = m.span.start
  print : e.print.val = mark bytes m

def Siblings.Valid (src : Slice U8) (x : SourceFile) (e : Siblings) : Prop :=
  ∀ owner, e.owner = some owner → ∀ p, At (specSource src) x owner p →
    ∀ role, (p.kind.layout.map Full.Slot.name)[e.slot.val]? = some role →
      List.Forall₂ (Sibling.Rel (specSource src)) e.list.val (p.childrenAt role)

def Known (src : Slice U8) (x : SourceFile) (memo : alloc.vec.Vec Siblings) : Prop :=
  ∀ e ∈ memo.val, e.Valid src x
```

Prove `mark_same`: `Full.sameName bytes n m = true → mark bytes n = mark bytes m`. Two constructors both give 0.

**Task 4.3. Building.** Prove, in this order:

- `same_spec`: `Handle.same a b ⦃ r => r = decide (a = b) ⦄`.
- `sibling_spec`: the result satisfies `Sibling.Rel`.
- `siblings_spec`: the result is `Valid`. The loop invariant is `Forall₂` over `take i`. `child_room_spec` gives room for the push and for `i + 1`. `Valid` speaks about every `p`: get the value from the known `p`, then apply the loop lemma to that same value for any other `p`.
- `padded_spec`: keeps `Known`, and the length is above `level`. New entries have no owner, so they are valid. There is room because `level` is `depth - 1`.
- `recall_spec`: `Known` in, `Known` out.

**Task 4.4. Skipping.** In `FullOverloadGroup.lean`, lift the local `skipped` fact out of `step_spec` into its own theorem and reuse it. In `FullOverloadMemo.lean` prove `select_spec` and `collected_spec`, both with the conclusion of `gather_spec`:

```lean
    select src x a owner entry ⦃ r => r.Rel src x n (p.childrenAt role) ⦄
```

A skipped member has a different print, so `paired` is false by `mark_same`. Its start does not matter, or `next` is already known, so `after` keeps its head.

**Task 4.5. The check.** `check_overload_check_ready` and `_using` take `(entry : Option Siblings) (valid : ∀ e, entry = some e → e.Valid src x)` and use `collected_spec` in place of `gather_spec`. Build with `lake build --wfail Proofs.TypeScript.Check.FullChoiceOverloadCheckBody`.

**Hand over:** no commit.

## Batch 5: proofs of the walk (Lean)

**Task 5.1. The walk.** In `Parser/FullCheckView.lean`:

```lean
structure Operations where
  read : Handle → Cursor → Result (Option Edge)
  evaluate : Handle → Stack → Progress → Result Progress

structure Sound (ops : Operations) (p : Projection) (step : Full.Best → Full.Visit → Full.Best)
    (keep : alloc.vec.Vec Siblings → Prop) : Prop where
  next : ∀ {h n c xs}, p.node h n → p.suffix h c xs →
    ops.read h c ⦃ r => p.EdgeRel h r xs ⦄
  visit : ∀ {h n s fs b a}, p.node h n → p.Path s fs → Winner b.best a → keep b.memo →
    ops.evaluate h s b ⦃ r => Winner r.best (step a ⟨n, path fs⟩) ∧ keep r.memo ⦄
```

In `FullCheckWalk.lean`, `Loop` and `advance` carry a `Progress`, the end returns `.Ok b.best`, and `Sound.iterate` takes one more hypothesis `keep b.memo`. `Post` does not change.

**Task 5.2. Entry.** In `FullCheckSource.lean`, `start` begins with `⟨none, alloc.vec.Vec.new Siblings⟩`, and the specs take `keep (alloc.vec.Vec.new Siblings)`. Follow the types through `FullCheckAdapter`, `FullCheckEvaluate`, `FullCheckSuite`, `FullCheckFind` and `FullCheckListLoop`. In the two proofs that ignore the list, use `fun _ => True`.

**Task 5.3. Joining.**

- Move `overload` out of `MemberHits` (`Check/FullModuleHits.lean`) into `Candidates.Rel`. Append it right after the member group, so the check order stays the same.
- `latest_spec`: a found entry is a member of the memo, so it is `Valid`.
- `survey_spec` takes `Known src x memo` and also returns `Known` for the new memo.
- `group_sound` uses `keep := Known src x`. The empty memo is `Known` by `List.not_mem_nil`.

**Task 5.4. Statements.** In `plans.py`, the contract for `overload_check` calls `check_overload_check src file h s entry` with the two hypotheses of Task 4.5. Make the same change in `Coverage.lean` and `Parser/FullCheckActive.lean`. The statements of `full_check_run`, `full_check_read` and `full_check_limit` must not change.

**Task 5.5. Check.** After Batch 4 is in, run `make ts-generate`, then `lake build --wfail Proofs` and `make ts-grammar` as in Task 2.5. **Hand over:** no commit.

## Batch 6: measure, document, merge

**Task 6.1. Corpus.** Run `make ts-corpus TS_CORPUS=<$W>/corpus/TypeScript/tests/cases` in `gen` under the workspace's memory cap. Expect no syntax differences and the same 22 files as in the handoff. A new difference stops the merge.

**Task 6.2. Benchmark.** Run `make ts-bench TS_CORPUS=<$W>/corpus/TypeScript/src` and the stress files on the final code.

**Task 6.3. Documents.** In `plans/2026-12-24-claude-handoff.md` add checkpoints for `1ecd73950` (the first-token cache, full hook passed, and it covers merge `3213e2af9`) and for Commit 1, replace the check timings and the overload stress line, and keep the remaining gaps. In `AGENTS.md`, in the paragraph on `Suite::candidates`, say that `survey` reads the header once and that `recall` keeps one sibling list per level.

**Commit 2.** Same steps as Commit 1. Message: `Compare TypeScript overload names by fingerprint first`. Paths: the same, plus `AGENTS.md` and the handoff.

**Merge.** Only on exit 0. Fast-forward `main` if it has not moved. Otherwise merge, check that no path outside the owned ones changed, and run the hook again on the merge. Tell both Rattle sessions the new SHA, because `check_stack::View` and the check signatures changed. Report the exact SHA, the timings and the gaps listed above, and say again that agreement with the TypeScript compiler is tested, not proved.

## If a proof gets stuck

- Batch 2 is useful alone. If Batch 4 or 5 stalls, merge Commit 1 and report the rest as open.
- Never weaken a statement in `Coverage.lean` to make a proof pass. Stop and report it.

## Appendix A: `pass_header.py`

```python
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1])
CHECKED = ROOT / "src/parser/full/checked.rs"
READ = r"header\(file, node\)"
ENTRY = re.compile(r"(pub\(crate\) fn (check_\w+)\()([^)]*)(\)[^{;]*\{\n)(.*?)(\n\}\n)", re.S)
INNER = ["index_candidates", "abrupt_candidates", "member_candidates", "leaf_candidates", "evaluate"]


def unwrap(body):
    found = re.search(r"^    if let Some\(info\) = " + READ + r" \{\n(.*?)\n    \}\n(.*)", body, re.S | re.M)
    if not found:
        return body
    inner = re.sub(r"^    ", "", found[1], flags=re.M)
    last = re.search(r"^return (.*);\Z", re.sub(r"^    ", "", inner, flags=re.M), re.S | re.M)
    starts = [m.start() for m in re.finditer(r"^    return ", inner, re.M)]
    if last and starts:
        inner = inner[: starts[-1]] + "    " + inner[starts[-1] + len("    return "):].removesuffix(";")
        return body[: found.start()] + inner
    return body[: found.start()] + inner + "\n" + found[2]


def lower(body):
    body = body.replace("Some(current) = header(file, node)", "Some(info) = header(file, node)")
    body = body.replace("current.", "info.")
    body = re.sub(r"if let Some\(info\) = " + READ + r"\s*&& ", "if ", body)
    body = re.sub(r"\s*&& let Some\(info\) = " + READ, "", body)
    body = re.sub(r"    let Some\(info\) = " + READ + r" else \{\n.*?\n    \};\n", "", body, flags=re.S)
    body = unwrap(body)
    return re.sub(r"&info\b(?!\.)", "info", body)


def imports(text):
    line = re.search(r"use crate::parser::full::check_view::(\{[^}]*\}|\w+);", text)
    names = set(re.findall(r"\w+", line[1])) | {"Header"}
    rest = text[: line.start()] + text[line.end():]
    names = {n for n in names if n == "Header" or re.search(r"\b" + n + r"\b", rest)}
    names = {n for n in names if n != "header" or re.search(r"\bheader\(", rest)}
    return text[: line.start()] + "use crate::parser::full::check_view::{" + ", ".join(sorted(names)) + "};" + text[line.end():]


def convert(path, checked, moved):
    text = path.read_text()

    def edit(m):
        if not re.search(READ, m[5]) or not re.search(r"\b" + m[2] + r"\(", checked):
            return m[0]
        moved.add(m[2])
        body = lower(m[5])
        args = m[3].replace("node: Handle", "node: Handle, info: &Header", 1)
        for name in ("node", "file"):
            if not re.search(r"\b" + name + r"\b", body):
                args = re.sub(r"\b" + name + ":", "_" + name + ":", args)
        return m[1] + args + m[4] + body + m[6]

    fresh = ENTRY.sub(edit, text)
    if path.name == "dialect.rs":
        fresh = re.sub(r"#\[expect\(clippy::question_mark[^\n]*\n(pub\(crate\) fn check_angle_check)", r"\1", fresh)
    if fresh != text:
        path.write_text(imports(fresh))


def calls(text, moved):
    for name in sorted(moved) + INNER:
        text = re.sub(r"(?<!fn )\b" + name + r"\(([^):]*?)\bnode\b", lambda m: name + "(" + m[1] + "node, info", text)
    for name in INNER:
        text = re.sub(r"(fn " + name + r"\([^)]*?node: Handle)", r"\1, info: &Header", text)
    return text


def tests():
    path = ROOT / "tests/unit/check/tuple_tests.rs"
    text = path.read_text()
    text = re.sub(r"check_tuple_check\(&file, (\w+)\)", r"check_tuple_check(&file, \1, &header(&file, \1).unwrap())", text)
    path.write_text(text.replace("check_view::child;", "check_view::{child, header};"))
    path = ROOT / "tests/unit/parser/full/checked_tests.rs"
    text = path.read_text()
    text = text.replace("check_view::child;", "check_view::{child, header};").replace("evaluate(src, &file, member, ", "evaluate(src, &file, member, &header(&file, member).unwrap(), ")
    path.write_text(text)
    for name in ("tests/unit/check/index_tests.rs", "tests/unit/check/loop_tests.rs", "tests/unit/check/method_tests.rs",
                 "tests/unit/check/signature_tests.rs", "examples/ts_scan/tree/full/checked.rs"):
        path = ROOT / name
        text = path.read_text()
        old = "        let hits = self.suite.candidates(node, path);\n"
        assert text.count(old) == 1, name
        path.write_text(text.replace(old, "        let Some(hits) = self.suite.survey(node, path) else {\n            return best;\n        };\n"))


SURVEY = """    #[must_use]
    pub fn survey(&self, node: Handle, path: &Stack) -> Option<Candidates> {
        if let Some(info) = check_view::header(self.file, node) {
            return Some(self.candidates(node, &info, path));
        }
        None
    }

    #[must_use]
    pub fn candidates("""


def main():
    checked = CHECKED.read_text()
    moved = set()
    for path in sorted((ROOT / "src/check").rglob("*.rs")):
        convert(path, checked, moved)
    checked = calls(checked, moved)
    checked = checked.replace("pub fn candidates(&self, node: Handle, path", "pub fn candidates(&self, node: Handle, info: &Header, path")
    checked = checked.replace(
        "        merge_local(&self.candidates(node, path), best)\n",
        "        match self.survey(node, path) {\n"
        "            Some(hits) => merge_local(&hits, best),\n"
        "            None => best,\n        }\n")
    checked = checked.replace("    #[must_use]\n    pub fn candidates(", SURVEY, 1)
    checked = checked.replace("use super::{FileError,", "use super::check_view::Header;\nuse super::{FileError,", 1)
    CHECKED.write_text(checked)
    tests()
    print(len(moved), *sorted(moved), sep="\n")


main()
```

## Appendix B: `memo.py`

Run it after Appendix A, from the worktree root.

```python
import re
from pathlib import Path
R=Path('crates/seedbed_typescript/src')
def sub(p,pairs):
    t=(R/p).read_text()
    for a,b in pairs:
        assert t.count(a)==1,(p,a,t.count(a)); t=t.replace(a,b)
    (R/p).write_text(t)
sub('parser/full.rs',[('''        self.0 < other.0
    }
}
''','''        self.0 < other.0
    }

    pub(super) fn same(self, other: Self) -> bool {
        self.0 == other.0
    }
}
''')])
sub('parser/full/check_stack.rs',[('''    Virtual { owner: NodeId, part: usize },
}
''','''    Virtual { owner: NodeId, part: usize },
}

impl Handle {
    #[must_use]
    pub fn same(self, other: Self) -> bool {
        match self {
            Self::Source => matches!(other, Self::Source),
            Self::Eof => matches!(other, Self::Eof),
            Self::Arena(a) => match other {
                Self::Arena(b) => a.same(b),
                Self::Source | Self::Eof | Self::Virtual { .. } => false,
            },
            Self::Virtual { owner: a, part: i } => match other {
                Self::Virtual { owner: b, part: j } => i == j && a.same(b),
                Self::Source | Self::Eof | Self::Arena(_) => false,
            },
        }
    }
}
'''),('''pub trait View {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge>;
    fn visit(&self, node: Handle, path: &Stack, best: Option<Issue>) -> Option<Issue>;
}
''','''#[derive(Clone, Copy)]
pub struct Sibling {
    pub start: usize,
    pub print: u64,
}

pub struct Siblings {
    pub owner: Option<Handle>,
    pub slot: usize,
    pub list: Vec<Sibling>,
}

pub struct Progress {
    pub best: Option<Issue>,
    pub memo: Vec<Siblings>,
}

pub trait View {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge>;
    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress;
}
'''),('''    resume(view, limit, Task::Enter(Handle::Source), stack, None)
''','''    let progress = Progress {
        best: None,
        memo: Vec::new(),
    };
    resume(view, limit, Task::Enter(Handle::Source), stack, progress)
'''),('''    mut best: Option<Issue>,
''','''    mut progress: Progress,
'''),('''                best = view.visit(node, &stack, best);
''','''                progress = view.visit(node, &stack, progress);
'''),('None => return Ok(best),','None => return Ok(progress.best),')])
sub('check/property_key.rs',[('''pub(super) fn fingerprint(''','''pub(super) fn member_print(src: &[u8], member: &MemberKey) -> u64 {
    fingerprint(src, &member.key) + 1
}

pub(super) fn fingerprint(''')])
p='check/overload_check.rs'
sub(p,[('use super::property_key::{MemberKey, member_key, same_member};','use super::property_key::{MemberKey, member_key, member_print, same_member};'),
('check_stack::{Frame, Handle, Issue, Stack}','check_stack::{Frame, Handle, Issue, Sibling, Siblings, Stack}'),
('use crate::text::Span;\n','use crate::text::Span;\nuse alloc::vec::Vec;\n'),
('fn anonymous(','''fn print(src: &[u8], file: &SourceFile, member: Handle, tag: Tag) -> u64 {
    if let Some(sort) = sort(tag)
        && !constructor(sort)
        && let Some(key) = member_key(src, file, member)
    {
        return member_print(src, &key);
    }
    0
}

fn sibling(src: &[u8], file: &SourceFile, member: Handle) -> Sibling {
    if let Some(info) = header(file, member) {
        return Sibling {
            start: info.span.start,
            print: print(src, file, member, info.tag),
        };
    }
    Sibling { start: 0, print: 0 }
}

fn siblings(src: &[u8], file: &SourceFile, owner: Handle, slot: usize) -> Siblings {
    let mut list = Vec::new();
    let mut i = 0;
    while let Some(member) = child(file, owner, slot, i) {
        list.push(sibling(src, file, member));
        i += 1;
    }
    Siblings {
        owner: Some(owner),
        slot,
        list,
    }
}

fn covers(entry: &Siblings, owner: Handle, slot: usize) -> bool {
    if let Some(known) = entry.owner {
        return known.same(owner) && entry.slot == slot;
    }
    false
}

fn padded(memo: Vec<Siblings>, level: usize) -> Vec<Siblings> {
    let mut memo = memo;
    while memo.len() <= level {
        memo.push(Siblings {
            owner: None,
            slot: 0,
            list: Vec::new(),
        });
    }
    memo
}

pub(crate) fn recall(
    src: &[u8],
    file: &SourceFile,
    info: &Header,
    path: &Stack,
    memo: Vec<Siblings>,
) -> Vec<Siblings> {
    if sort(info.tag).is_some()
        && let Some(frame) = path.ancestor(0)
        && let Some(key) = listed(frame)
        && let Some(slot) = locate(file, frame.parent, key)
    {
        let level = path.depth() - 1;
        let mut memo = padded(memo, level);
        if !covers(&memo[level], frame.parent, slot) {
            memo[level] = siblings(src, file, frame.parent, slot);
        }
        return memo;
    }
    memo
}

fn relevant(entry: Sibling, mine: u64, start: usize, group: Group) -> bool {
    entry.print == mine || (group.next.is_none() && start < entry.start)
}

fn select(
    src: &[u8],
    file: &SourceFile,
    a: &Subject,
    owner: Handle,
    entry: &Siblings,
) -> Group {
    let mine = print(src, file, a.node, a.info.tag);
    let mut group = empty();
    let mut i = 0;
    while i < entry.list.len() {
        if relevant(entry.list[i], mine, a.info.span.start, group)
            && let Some(member) = child(file, owner, entry.slot, i)
        {
            group = step(src, file, a, group, member);
        }
        i += 1;
    }
    group
}

fn collected(
    src: &[u8],
    file: &SourceFile,
    a: &Subject,
    place: (Handle, usize),
    entry: Option<&Siblings>,
) -> Group {
    let (owner, slot) = place;
    if let Some(entry) = entry
        && covers(entry, owner, slot)
    {
        return select(src, file, a, owner, entry);
    }
    gather(src, file, a, owner, slot)
}

fn anonymous('''),
('''    path: &Stack,
) -> Option<Issue> {
    if let Some(a) = subject(''','''    path: &Stack,
    entry: Option<&Siblings>,
) -> Option<Issue> {
    if let Some(a) = subject('''),
('let group = gather(src, file, &a, frame.parent, slot);','let group = collected(src, file, &a, (frame.parent, slot), entry);')])
p='parser/full/checked.rs'
t=(R/p).read_text()
t=t.replace('use super::check_stack::{Cursor, Edge, Handle, Issue, Limit, Stack, View, earlier, walk};','use super::check_stack::{\n    Cursor, Edge, Handle, Issue, Limit, Progress, Siblings, Stack, View, earlier, walk,\n};')
t=t.replace('overload_check::check_overload_check;','overload_check::{check_overload_check, recall};')
t=re.sub(r'(pub fn candidates\(&self, node: Handle, info: &Header, path: &Stack)',r'\1, entry: Option<&Siblings>',t)
for x,y in [
 ("    pub class_member: Option<Issue>,\n    pub overload: Option<Issue>,\n","    pub class_member: Option<Issue>,\n"),
 ("    pub members: Members,\n","    pub members: Members,\n    pub overload: Option<Issue>,\n"),
 ("        let members = member_candidates(self.src, self.file, node, info, path);\n","        let members = member_candidates(self.src, self.file, node, info, path);\n        let overload = check_overload_check(self.src, self.file, node, path, entry);\n"),
 ("            members,\n","            members,\n            overload,\n"),
 ("        overload: check_overload_check(src, file, node, path),\n",""),
 ("    let best = earlier(best, hits.class_member);\n    earlier(best, hits.overload)\n","    earlier(best, hits.class_member)\n"),
 ("    let best = members(&hits.members, best);\n","    let best = members(&hits.members, best);\n    let best = earlier(best, hits.overload);\n")]:
    assert t.count(x)==1,(x,t.count(x)); t=t.replace(x,y)
a=t.index('    fn visit(&self'); b=t.index('\npub fn run(')
t=t[:a]+'''    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let (hits, memo) = self.survey(node, path, progress.memo);
        let best = match hits {
            Some(hits) => merge_local(&hits, progress.best),
            None => progress.best,
        };
        Progress { best, memo }
    }
}

fn latest(memo: &[Siblings], depth: usize) -> Option<&Siblings> {
    if depth > 0 && depth <= memo.len() {
        return Some(&memo[depth - 1]);
    }
    None
}
'''+t[b:]
a=t.index('    #[must_use]\n    pub fn survey('); b=t.index('    #[must_use]\n    pub fn candidates(')
t=t[:a]+t[b:]
at='    #[must_use]\n    pub fn candidates('
assert t.count(at)==1
t=t.replace(at,"""    #[must_use]
    pub fn survey(
        &self,
        node: Handle,
        path: &Stack,
        memo: Vec<Siblings>,
    ) -> (Option<Candidates>, Vec<Siblings>) {
        match check_view::header(self.file, node) {
            Some(info) => {
                let memo = recall(self.src, self.file, &info, path, memo);
                let entry = latest(&memo, path.depth());
                (Some(self.candidates(node, &info, path, entry)), memo)
            }
            None => (None, memo),
        }
    }

"""+at)
t=t.replace("use crate::text::Span;\n","use crate::text::Span;\nuse alloc::vec::Vec;\n",1)
(R/p).write_text(t)
T=Path('crates/seedbed_typescript')
OLD='fn visit(&self, node: Handle, path: &Stack, best: Option<Issue>) -> Option<Issue> {'
NEW='fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {'
for q in ['tests/unit/check/index_tests.rs','tests/unit/check/loop_tests.rs','tests/unit/check/method_tests.rs','tests/unit/check/signature_tests.rs','examples/ts_scan/tree/full/checked.rs']:
    t=(T/q).read_text(); assert t.count(OLD)==1,q
    t=t.replace(OLD,NEW)
    t=t.replace('        let Some(hits) = self.suite.survey(node, path) else {\n            return best;\n        };\n','        let (hits, memo) = self.suite.survey(node, path, progress.memo);\n        let Some(hits) = hits else {\n            return Progress {\n                best: progress.best,\n                memo,\n            };\n        };\n')
    t=t.replace('        merge_local(&hits, best)\n    }\n}','        Progress {\n            best: merge_local(&hits, progress.best),\n            memo,\n        }\n    }\n}')
    t=t.replace('values.members.overload','values.overload')
    t=re.sub(r'(check_stack::\{[^}]*?)Issue,',r'\1Issue, Progress,',t,count=1)
    (T/q).write_text(t)
q='tests/unit/parser/full/check_stack_tests.rs'
t=(T/q).read_text().replace(OLD,NEW).replace('NodeId, Role, Span,','NodeId, Progress, Role, Span,')
t=t.replace('        earlier(best, hit)\n','        Progress {\n            best: earlier(progress.best, hit),\n            memo: progress.memo,\n        }\n')
t=t.replace('            assert_eq!(path.depth(), n);\n        }\n        best\n','            assert_eq!(path.depth(), n);\n        }\n        progress\n')
t+="""
#[test]
fn handles_are_the_same_only_with_equal_parts() {
    let arena = |i| Handle::Arena(NodeId(i));
    let part = |i, part| Handle::Virtual {
        owner: NodeId(i),
        part,
    };
    let handles = [
        Handle::Source,
        Handle::Eof,
        arena(1),
        arena(2),
        part(1, 0),
        part(1, 1),
        part(2, 0),
    ];
    for (i, a) in handles.into_iter().enumerate() {
        for (j, b) in handles.into_iter().enumerate() {
            assert_eq!(a.same(b), i == j);
        }
    }
}
"""
(T/q).write_text(t)
```

## Appendix C: `overload_tests.rs`

```rust
use alloc::borrow::ToOwned;
use alloc::string::String;

use crate::full::FileKind;
use crate::full::checked::{Error, read};

fn issue(src: &str) -> Option<(usize, String)> {
    match read(src.as_bytes(), FileKind::Ts, 1024, usize::MAX) {
        Ok(_) => None,
        Err(Error::Violation(hit)) => {
            Some((hit.priority, src[hit.span.start..hit.span.stop].to_owned()))
        }
        Err(Error::File(_) | Error::Capacity) => panic!("expected a tree for {src}"),
    }
}

#[test]
fn members_after_a_nested_class_still_see_their_siblings() {
    let nested = "class A { m() { class B { m() {} n() {} } } n() { class C { m() {} } } }";
    assert_eq!(issue(nested), None);
    let repeated = "class A { m() { class B { m() {} } } n() {} n() {} }";
    assert_eq!(issue(repeated).map(|hit| hit.1), Some("n".to_owned()));
    let inner = "class A { m() { class B { k() {} k() {} } } }";
    assert_eq!(issue(inner).map(|hit| hit.1), Some("k".to_owned()));
}

#[test]
fn sibling_lists_at_one_depth_stay_apart() {
    let blocks = "function f() { function g() {} } function h() { function g() {} }";
    assert_eq!(issue(blocks), None);
    let types = "interface I { m(): void } class C { m() {} } namespace N { function m() {} }";
    assert_eq!(issue(types), None);
    let last = "class C { m() {} } class D { m() {} m() {} }";
    assert_eq!(issue(last).map(|hit| hit.1), Some("m".to_owned()));
}

#[test]
fn a_known_implementation_is_found_past_other_members() {
    assert_eq!(issue("class C { a(); a() {} b(); b() {} }"), None);
    let named = issue("class C { a(); b() {} a() {} }");
    assert_eq!(named.map(|hit| hit.1), Some("b".to_owned()));
}
```
