import Spec.TypeScript.EvalTrace
import Spec.TypeScript.Full.ImportClauseRun
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d stop : Nat} {n : Node}
  {tr : Derivation} {v : Option Node × Option Node}

private theorem imports_first
    (hit : run grammar src d .named_imports ctx pos = .hit n stop tr) :
    ∃ t rest, scan src pos .normal ctx.mode = .ok t ∧ tr.tokens = t :: rest := by
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos namedImports = .hit n stop tr at hit
    rw [namedImports] at hit
    obtain ⟨_, _, body, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨e, group, _⟩ := eval_mapWithContext_hit.mp body
    rw [specifierList] at group
    obtain ⟨_, _, _, middle, last, opening, _, _, rfl⟩ := eval_delimited_hit.mp group
    obtain ⟨hs, _, _, rfl⟩ := normalToken_hit opening
    exact ⟨e.left, (middle.append last).tokens, hs, rfl⟩

private theorem namespace_first
    (hit : run grammar src d .namespace_import ctx pos = .hit n stop tr) :
    ∃ t rest, scan src pos .normal ctx.mode = .ok t ∧ tr.tokens = t :: rest := by
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos namespaceImport = .hit n stop tr at hit
    rw [namespaceImport] at hit
    obtain ⟨_, _, body, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨star, _⟩, pair, _⟩ := eval_mapWithContext_hit.mp body
    obtain ⟨_, _, rest, head, _, rfl⟩ := eval_seq_hit.mp pair
    obtain ⟨hs, _, _, rfl⟩ := normalToken_hit head
    exact ⟨star, rest.tokens, hs, rfl⟩

private theorem bindings_first
    (hit : run grammar src d .named_bindings ctx pos = .hit n stop tr) :
    ∃ t rest, scan src pos .normal ctx.mode = .ok t ∧ tr.tokens = t :: rest := by
  cases d with
  | zero => cases hit
  | succ d =>
    change eval src (run grammar src d) ctx pos namedBindings = .hit n stop tr at hit
    rw [namedBindings, eval] at hit
    split at hit
    · obtain ⟨_, _, inner, rfl⟩ := eval_tag_hit.mp hit
      rw [eval_ref] at inner
      have first := imports_first inner
      exact first
    · obtain ⟨_, _, inner, rfl⟩ := eval_tag_hit.mp hit
      rw [eval_ref] at inner
      have first := namespace_first inner
      exact first

private theorem importBindings_first
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    ∃ t rest, scan src pos .normal ctx.mode = .ok t ∧ tr.tokens = t :: rest := by
  unfold importBindingsReply at hit
  split at hit
  · split at hit
    · contradiction
    next names q trace hn => cases hit; exact bindings_first hn
  · contradiction
  next name next first h =>
    split at hit
    · contradiction
    next names last rest _ =>
      cases hit
      cases d with
      | zero => cases h
      | succ d =>
        rw [run_identifier_reference] at h
        cases hs : scan src pos .normal ctx.mode with
        | error => rw [hs] at h; cases h
        | ok t =>
          rw [hs, nameReply] at h
          split at h
          · cases h; exact ⟨t, rest.tokens, rfl, rfl⟩
          · contradiction

private theorem importBindings_segment (hp : pos ≤ src.length)
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    Segment src ctx.mode pos stop tr.tokens :=
  eval_safe (run_safe grammar src d) importBindings ctx pos hp v stop tr (eval_importBindings.trans hit)

theorem importBindingsReply_progress (hp : pos ≤ src.length)
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨_, _, _, ht⟩ := importBindings_first hit
  have seg := importBindings_segment hp hit
  rw [ht] at seg
  exact ⟨seg.progress.mpr (List.cons_ne_nil _ _), seg.bounds.2⟩

theorem importBindingsReply_start {first : Token} (hs : scan src pos .normal ctx.mode = .ok first)
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) : first.span.start ≤ stop := by
  obtain ⟨t, _, ht, tokens⟩ := importBindings_first hit
  rw [hs] at ht
  cases ht
  have b := (scan_valid hs).1.1.bounds
  have seg := importBindings_segment (Nat.le_trans b.1 b.2) hit
  rw [tokens] at seg
  cases seg with
  | cons _ hn rest =>
    have lt : first.span.start < first.span.stop := by simpa [hn] using (scan_valid hs).1.2.2
    exact Nat.le_trans (Nat.le_of_lt lt) rest.bounds.1

theorem importBindingsReply_bounds {start : Nat}
    (left : start ≤ pos ∨ ∃ t, scan src pos .normal ctx.mode = .ok t ∧ start = t.span.start)
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    start ≤ stop ∧ stop ≤ src.length := by
  obtain ⟨_, _, hs, _⟩ := importBindings_first hit
  have b := (scan_valid hs).1.1.bounds
  obtain ⟨lt, le⟩ := importBindingsReply_progress (Nat.le_trans b.1 b.2) hit
  refine ⟨?_, le⟩
  rcases left with hp | ⟨t, ht, rfl⟩
  · exact Nat.le_trans hp (Nat.le_of_lt lt)
  · exact importBindingsReply_start ht hit

end Spec.TypeScript.Full
