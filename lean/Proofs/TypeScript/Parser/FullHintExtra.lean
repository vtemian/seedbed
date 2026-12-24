import Proofs.TypeScript.Parser.FullHintType
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

abbrev testAt (src : Slice U8) (batch : Batch) (x : file.FirstElement) (pass : Full.FilePass) :=
  Full.hintAt (specSource src) (pass.context batch.kind.spec)
    (trace.report (slice batch.log x.tokens)).tokens

private theorem left_spec (src : Slice U8) (batch : Batch) (x : file.FirstElement)
    (d : Usize) (slot : trace.Slot) (pass : Full.FilePass)
    (which : (if x.diagnostic.isSome then Full.FilePass.reparse else .first) = pass)
    (h32 : U32.max < Usize.max) (log : batch.log.Valid)
    (bound : x.tokens.stop.val ≤ batch.log.entries.length) :
    at_left src batch x d slot ⦃ r => ProbePost (specSource src) d.val
      (slot.left && testAt src batch x pass slot.token.span.stop.val) r ⦄ := by
  have retry : core.option.Option.is_some x.diagnostic = x.diagnostic.isSome := by
    cases x.diagnostic <;> rfl
  rw [at_left]
  cases h : slot.left with
  | false => simp [ProbePost]
  | true =>
    simp only [↓reduceIte, retry, file.request_eq,
      Std.bind_ok, which, Bool.true_and]
    exact probe_spec src batch x.tokens ⟨slot.token.span.stop, d, full.project (pass.context batch.kind.spec)⟩
      pass rfl log bound h32

private theorem any_step (f : Nat → Bool) (x : trace.Slot) (xs : List trace.Slot) :
    (trace.stops (x :: xs)).any f =
      (x.left && f x.token.span.stop.val || (trace.stops xs).any f) := by
  cases h : x.left <;> simp [trace.stops, h]

private theorem extra_steps (src : Slice U8) (batch : Batch) (x : file.FirstElement)
    (d i : Usize) (pass : Full.FilePass)
    (which : (if x.diagnostic.isSome then Full.FilePass.reparse else .first) = pass)
    (h32 : U32.max < Usize.max) (log : batch.log.Valid)
    (bound : x.tokens.stop.val ≤ batch.log.entries.length) :
    extra_loop src batch.kind batch.log batch.entries x.start x.item x.tokens.start x.tokens.stop
      x.diagnostic d i ⦃ r => ProbePost (specSource src) d.val
      ((trace.stops (remaining batch.log x.tokens.stop i.val)).any (testAt src batch x pass)) r ⦄ := by
  unfold extra_loop
  split
  · have more : i.val < x.tokens.stop.val := by scalar_tac
    apply WP.spec_bind (remaining_step batch.log x.tokens.stop i log bound more)
    rintro r ⟨slot, rfl, stepEq⟩
    rw [stepEq, any_step]
    apply WP.spec_bind (left_spec src batch x d slot pass which h32 log bound)
    intro found hit
    cases found with
    | Err => exact (WP.spec_ok _).mpr hit
    | Ok value =>
      change value = (slot.left && testAt src batch x pass slot.token.span.stop.val) at hit
      rw [← hit]
      cases value with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        step as ⟨j, hj⟩
        rw [← hj]
        exact extra_steps src batch x d j pass which h32 log bound
  · rw [WP.spec_ok, remaining_empty batch.log (by scalar_tac)]
    rfl
termination_by x.tokens.stop.val - i.val
decreasing_by scalar_decr_tac

theorem extra_spec (src : Slice U8) (batch : Batch) (x : file.FirstElement) (d : Usize)
    {s : Parser} {e : Full.FirstElement (specSource src) batch.kind.spec}
    (h32 : U32.max < Usize.max) (log : batch.log.Valid)
    (valid : x.Valid (specSource src) {s with log := batch.log} e) :
    extra src batch x d ⦃ r => ProbePost (specSource src) d.val
      ((trace.stops (slice batch.log x.tokens)).any (testAt src batch x e.item.pass)) r ⦄ := by
  have which : (if x.diagnostic.isSome then Full.FilePass.reparse else .first) = e.item.pass := by
    rw [valid.diagnostic.isSome, e.context_eq]
  exact extra_steps src batch x d x.tokens.start e.item.pass which h32 log valid.bound

end seedbed_typescript.parser.full.file_hints
