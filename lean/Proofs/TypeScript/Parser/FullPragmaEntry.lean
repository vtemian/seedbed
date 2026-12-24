import Proofs.TypeScript.Parser.FullPragmaItem
import Proofs.TypeScript.Lexical.Trivia
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.entry

open Spec.TypeScript

private theorem loop_spec (src : Slice U8) (pos : Usize) (found : Option Pragma) :
    parse_pragma_loop pos src found ⦃ r => r.map Pragma.view =
      Full.onlyPragma (found.map Pragma.view) (Full.remainingPragmas (specSource src) pos.val) ⦄ := by
  unfold parse_pragma_loop
  step as ⟨entry, he⟩
  rw [Full.onlyPragma_step, ← he]
  cases entry with
  | Err => simp [specLex]
  | Ok current =>
    cases current with
    | none => simp [specLex]
    | some t =>
      have scan : Initial.triviaStep (specSource src) pos.val = .ok (some (specTrivia t)) := he.symm
      obtain ⟨start, lo, hi⟩ := Initial.triviaStep_progress scan
      change pos.val < t.span.stop.val at lo
      change t.span.stop.val ≤ (specSource src).length at hi
      have low : t.span.start.val ≤ t.span.stop.val := by
        change t.span.start.val = pos.val at start
        rw [start]
        exact lo.le
      step with one_spec src t low hi as ⟨item, eq⟩
      simp only [specLex, Option.map_some, ← eq]
      cases item with
      | none => exact loop_spec src t.span.stop found
      | some p =>
        cases found with
        | some => simp [core.option.Option.is_some]
        | none =>
          simpa only [core.option.Option.is_some, Std.bind_ok, Option.map_none, Option.map_some,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
            loop_spec src t.span.stop (some p)
termination_by (specSource src).length - pos.val
decreasing_by all_goals exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

theorem parse_pragma_spec (src : Slice U8) (kind : FileKind) :
    parse_pragma src ⦃ r =>
      r.map Pragma.view = Full.singlePragma (specSource src) ∧
      Full.pragmaBody.run kind (specSource src) = (r.map Pragma.view).map Full.Pragma.choice ⦄ := by
  apply WP.spec_mono (loop_spec src 0#usize none)
  intro r result
  change r.map Pragma.view = Full.onlyPragma none (Full.remainingPragmas (specSource src) 0) at result
  rw [Full.onlyPragma_start] at result
  exact ⟨result, by rw [Full.pragmaBody_run, result]⟩

theorem parse_reference_directive_spec (src : Slice U8) (kind : FileKind) (item : Option Pragma)
    (h : item.map Pragma.view = Full.singlePragma (specSource src)) :
    parse_reference_directive item ⦃ r =>
      r.map Reference.view = (Full.singlePragma (specSource src)).bind Full.Pragma.referenceValue ∧
      Full.referenceBody.run kind (specSource src) =
        (r.map Reference.view).map Full.ReferenceDirective.choice ⦄ := by
  rw [Full.referenceBody_run, ← h, parse_reference_directive]
  cases item with
  | none => rw [WP.spec_ok]; exact ⟨rfl, rfl⟩
  | some value => cases value <;> rw [WP.spec_ok] <;> exact ⟨rfl, rfl⟩

theorem parse_amd_directive_spec (src : Slice U8) (kind : FileKind) (item : Option Pragma)
    (h : item.map Pragma.view = Full.singlePragma (specSource src)) :
    parse_amd_directive item ⦃ r =>
      r.map Amd.view = (Full.singlePragma (specSource src)).bind Full.Pragma.amdValue ∧
      Full.amdBody.run kind (specSource src) =
        (r.map Amd.view).map Full.AmdDirective.choice ⦄ := by
  rw [Full.amdBody_run, ← h, parse_amd_directive]
  cases item with
  | none => rw [WP.spec_ok]; exact ⟨rfl, rfl⟩
  | some value => cases value <;> rw [WP.spec_ok] <;> exact ⟨rfl, rfl⟩

theorem published_choices_spec (src : Slice U8) (kind : FileKind) :
    (do
      let p ← parse_pragma src
      let refValue ← parse_reference_directive p
      let amd ← parse_amd_directive p
      ok (p, refValue, amd)) ⦃ result =>
      Full.pragmaBody.run kind (specSource src) =
        (result.1.map Pragma.view).map Full.Pragma.choice ∧
      Full.referenceBody.run kind (specSource src) =
        (result.2.1.map Reference.view).map Full.ReferenceDirective.choice ∧
      Full.amdBody.run kind (specSource src) =
        (result.2.2.map Amd.view).map Full.AmdDirective.choice ⦄ := by
  apply WP.spec_bind (parse_pragma_spec src kind)
  rintro item ⟨single, label⟩
  apply WP.spec_bind (parse_reference_directive_spec src kind item single)
  rintro refValue ⟨_, reference⟩
  apply WP.spec_bind (parse_amd_directive_spec src kind item single)
  rintro amd ⟨_, dependency⟩
  rw [WP.spec_ok]
  exact ⟨label, reference, dependency⟩

end seedbed_typescript.parser.full.pragma.entry
