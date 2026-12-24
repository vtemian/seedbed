import Proofs.TypeScript.Lexical.ScanTerminator
import Spec.TypeScript.Lexical.Conflict
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.conflict

open Spec.TypeScript

@[step]
theorem ending_at_spec (src : Slice U8) (start stop : Usize) :
    ending_at src start stop ⦃ r =>
      r = (lineTerminator (specSource src) start.val == some stop.val) ⦄ := by
  unfold ending_at
  step as ⟨ending, he⟩
  rw [← he]
  cases ending with
  | none => simp
  | some next =>
    have h : next = stop ↔ next.val = stop.val :=
      ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
    rw [WP.spec_ok]
    exact Bool.eq_iff_iff.mpr (by simp [h])

@[step]
theorem at_line_start_spec (src : Slice U8) (pos : Usize) :
    at_line_start src pos ⦃ r => r = atLineStart (specSource src) pos.val ⦄ := by
  unfold at_line_start atLineStart
  split
  · next h => subst pos; simp
  next hz =>
    have hp : pos.val ≠ 0 := fun he => hz (UScalar.eq_of_val_eq he)
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    have h1 : 1 ≤ pos.val := by scalar_tac
    rw [show i.val = pos.val - 1 by scalar_tac] at hb
    simp only [beq_eq_false_iff_ne.mpr hp, decide_eq_true h1, Bool.true_and, Bool.false_or, ← hb]
    split
    · next h => simp [h]
    next h =>
      simp only [Bool.eq_false_iff.mpr h, Bool.false_or]
      split
      · step as ⟨j, hj⟩
        simp only [decide_eq_true (show 3 ≤ pos.val by scalar_tac), Bool.true_and,
          ← show j.val = pos.val - 3 by scalar_tac]
        exact ending_at_spec src j pos
      · simp [show ¬ 3 ≤ pos.val by scalar_tac]

end seedbed_typescript.scanner.conflict
