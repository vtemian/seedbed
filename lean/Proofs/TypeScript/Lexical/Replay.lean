import Proofs.TypeScript.Lexical.IdentifierUnit
import Spec.TypeScript.Lexical.Replay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.name

open Spec.TypeScript

@[step]
theorem decode_name_unit_spec (src : Slice U8) (pos : Usize) :
    decode_name_unit src pos ⦃ r =>
      r.map identifier.specUnit = decodeNameUnit (specSource src) pos.val ⦄ := by
  unfold decode_name_unit decodeNameUnit
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err => simp [utf8.specCharacter]
  | Ok opt =>
    cases opt with
    | none => simp [utf8.specCharacter]
    | some s =>
      simp [utf8.specCharacter]
      split
      · rw [ite_eq_left (show s.value.val = 92 by scalar_tac)]
        step as ⟨e, hs⟩
        cases e <;> simp [← hs, identifier.specUnit, escape.specEscape]
      · rw [ite_eq_right (show s.value.val ≠ 92 by scalar_tac)]
        simp [identifier.specUnit]

@[step]
theorem replay_unit_spec (src : Slice U8) (pos stop : Usize) :
    replay_unit src pos stop ⦃ r =>
      r.map identifier.specUnit = replayUnit (specSource src) pos.val stop.val ⦄ := by
  unfold replay_unit replayUnit
  split
  · rw [ite_eq_right (show ¬ pos.val < stop.val by scalar_tac)]
    simp
  · rw [ite_eq_left (show pos.val < stop.val by scalar_tac)]
    step as ⟨unit, hu⟩
    rw [← hu]
    cases unit with
    | none => simp
    | some u =>
      simp [identifier.specUnit]
      split <;> simp [identifier.specUnit]

end seedbed_typescript.scanner.name
