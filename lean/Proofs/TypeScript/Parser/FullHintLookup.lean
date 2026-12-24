import Proofs.TypeScript.Parser.FullHintRanges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

private theorem imported_steps (log : trace.Trace) (i : Usize) (valid : log.Valid) :
    imported_loop log i ⦃ r => r = (trace.report (log.entries.drop i.val)).imported ⦄ := by
  unfold imported_loop
  rw [trace.Trace.checkpoint, Std.bind_ok]
  split
  · have hi : i.val < log.entries.length := by
      rw [trace.Trace.entries_length valid]
      scalar_tac
    apply WP.spec_bind (trace.Trace.trace_slot_spec log i valid)
    rintro r rfl
    rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]
    cases mark : log.entries[i.val].imported with
    | true =>
      simp only [mark, ↓reduceIte, WP.spec_ok, trace.report, List.any_cons, Bool.true_or]
    | false =>
      simp only [mark, Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, hj⟩
      apply WP.spec_mono (imported_steps log j valid)
      intro b eq
      simp only [eq, hj, trace.report, List.any_cons, mark, Bool.false_or]
  · have done : log.entries.length ≤ i.val := by
      rw [trace.Trace.entries_length valid]
      scalar_tac
    rw [List.drop_eq_nil_of_le done, WP.spec_ok]
    rfl
termination_by log.live.val - i.val
decreasing_by scalar_decr_tac

theorem imported_spec (log : trace.Trace) (valid : log.Valid) :
    imported log ⦃ r => r = (trace.report log.entries).imported ⦄ :=
  imported_steps log 0#usize valid

private theorem at_dot_eq (prev : Bool) (x : token.Token) (pos : Usize) :
    at_dot prev x.kind x.span.start pos =
      ok (prev && (specToken x).kind == .dot && (specToken x).span.start == pos.val) := by
  have kind : (specToken x).kind = specTokenKind x.kind := rfl
  have span : (specToken x).span.start = x.span.start.val := rfl
  have key : specTokenKind .Dot = .dot := rfl
  by_cases hk : specTokenKind x.kind = .dot <;> by_cases he : x.span.start.val = pos.val
  all_goals
    cases prev <;> simp [at_dot, kind_eq, key, kind, span, hk, he, UScalar.eq_equiv]

private theorem dot_steps (log : trace.Trace) (stop pos i : Usize) (prev : Bool)
    (valid : log.Valid) (bound : stop.val ≤ log.entries.length) :
    import_dot_loop log stop pos i prev ⦃ r => r =
      Full.seenDot pos.val prev (trace.report (remaining log stop i.val)).tokens ⦄ := by
  unfold import_dot_loop
  split
  · have more : i.val < stop.val := by scalar_tac
    apply WP.spec_bind (remaining_step log stop i valid bound more)
    rintro r ⟨x, rfl, stepEq⟩
    simp only [stepEq, at_dot_eq, Std.bind_ok]
    simp only [trace.report, List.map_cons, Full.seenDot]
    split
    next found => rw [found, Bool.true_or, WP.spec_ok]
    next absent =>
      rw [import_word_eq, Std.bind_ok]
      step as ⟨j, hj⟩
      rw [Bool.eq_false_iff.mpr absent, Bool.false_or, ← hj]
      exact dot_steps log stop pos j (specTokenKind x.token.kind == .kwImport) valid bound
  · rw [WP.spec_ok, remaining_empty log (by scalar_tac)]
    rfl
termination_by stop.val - i.val
decreasing_by scalar_decr_tac

theorem import_dot_spec (log : trace.Trace) (span : text.Span) (pos : Usize)
    (valid : log.Valid) (bound : span.stop.val ≤ log.entries.length) :
    import_dot log span pos ⦃ r => r = Full.importDot pos.val (trace.report (slice log span)).tokens ⦄ := by
  rw [← Full.seenDot_eq]
  exact dot_steps log span.stop pos span.start false valid bound

end seedbed_typescript.parser.full.file_hints
