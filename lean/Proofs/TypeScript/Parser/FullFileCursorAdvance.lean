import Proofs.TypeScript.Parser.FullFilePick
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

variable {src : Slice U8} {original s u : full.Parser} {plan : Plan} {p : Point}
  {c : Full.FileCursor (specSource src) plan.kind.spec} {t : token.Token}

def Advanced (h : Ready src original plan s p c)
    (r : core.result.Result Step dispatch.StageError) (out : full.Parser) : Prop :=
  match r with
  | .Err err => Problem (specSource src) plan.depth.val h.rows err
  | .Ok (.Eof span) =>
    ∃ eof, h.rows = .ok ([], p.pos.val, eof) ∧ eof.span = specSpan span ∧
      out.log.Valid ∧ out.nodes = s.nodes ∧ out.mode = s.mode ∧
      out.log.tokens.map specToken = s.log.tokens.map specToken ++ [eof]
  | .Ok (.SelectedStatement id point) =>
    ∃ item e, Taken h item out e ∧ id = item.id ∧ point.pos = item.span.stop ∧
      Ready src original plan out point (Full.nextCursor true c e.stop)

private theorem next_spec {h : Ready src original plan s p c} {item : full.Parsed}
    {e : Full.FileElement (specSource src) plan.kind.spec} (taken : Taken h item u e) :
    (do
      let k ← file_cursor.advance (alloc.vec.Vec.deref plan.entries)
        (alloc.vec.Vec.deref plan.candidates) p.cursor item.span.stop
      ok (core.result.Result.Ok (Step.SelectedStatement item.id ⟨item.span.stop, k⟩), u))
      ⦃ r out => Advanced h r out ⦄ := by
  have row : file_cursor.Valid (specSource src) original
      (alloc.vec.Vec.deref plan.entries).val (alloc.vec.Vec.deref plan.candidates).val p.cursor c :=
    by simpa [alloc.vec.Vec.deref] using h.row
  apply WP.spec_bind (file_cursor.advance_spec h.regular row item.span.stop)
  intro k valid
  rw [WP.spec_ok]
  refine ⟨item, e, taken, rfl, rfl, h.width, h.regular, h.prior, h.valid,
    h.mode.trans (congrArg specMode taken.mode.symm), taken.valid, h.nodes.trans taken.nodes,
    ?_, ?_, ?_⟩
  · rw [taken.node.1]
    simpa [alloc.vec.Vec.deref] using valid
  · rw [← taken.node.1]; exact e.progress.2
  · rw [← taken.node.1]; exact h.aligned.advance taken.pick

theorem advance_spec (h : Ready src original plan s p c) :
    advance src plan s p ⦃ r u => Advanced h r u ⦄ := by
  rw [advance]
  apply WP.spec_bind (scanner.scan_correct src p.pos .Normal s.mode)
  intro scan hs
  simp only [specGoal, ← h.mode] at hs
  cases scan with
  | Err err =>
    rw [WP.spec_ok]
    exact .inr ⟨_, _, rfl, rfl, Full.selection_lexical hs.symm⟩
  | Ok head =>
    have key : Initial.scan (specSource src) p.pos.val .normal plan.kind.spec.mode =
        .ok (specToken head) := hs.symm
    simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, show specTokenKind .Eof = .eof by rfl,
      show specTokenKind head.kind = (specToken head).kind by rfl]
    by_cases eof : (specToken head).kind = .eof
    · simp only [ite_eq_left eof]
      step with trace.Trace.trace_push_spec s.log head h.log as ⟨r, log, post⟩
      rcases post with ⟨rfl, rfl, full⟩ | ⟨rfl, hv, _, ht⟩
      · erw [WP.spec_ok]
        exact .inl (.capacity s h.log (.inr (by rw [← full]; exact h.log)))
      erw [WP.spec_ok]
      exact ⟨_, Full.selection_eof key eof, rfl, hv, rfl, rfl, by simp [ht]⟩
    rw [ite_eq_right eof]
    apply WP.spec_bind (pick_spec h key eof)
    rintro ⟨r, out⟩ post
    cases r with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact post
    | Ok item =>
      step as ⟨cf, hcf⟩
      subst cf
      obtain ⟨e, taken⟩ := post
      exact next_spec taken

end seedbed_typescript.parser.full.file_reparse
