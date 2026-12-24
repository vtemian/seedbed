import Proofs.TypeScript.Lexical.StringCharacter
import Proofs.TypeScript.Lexical.Utf16
import Spec.TypeScript.Lexical.StringReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

open Spec.TypeScript

def specDecoded (a : DecodedUnit) : List Nat × Nat :=
  (specUnits a.units, a.next.val)

@[step]
theorem replay_string_unit_spec (src : Slice U8) (pos stop : Usize) (quote : StringQuote) :
    replay_string_unit src pos stop quote ⦃ r => r.map specDecoded =
      (replayStringUnit (specSource src) pos.val stop.val (specQuote quote)).map
        (fun u => (u.units, u.next)) ⦄ := by
  unfold replay_string_unit replayStringUnit
  split
  · rw [ite_eq_right (show ¬ pos.val < stop.val by scalar_tac)]
    simp
  · rw [ite_eq_left (show pos.val < stop.val by scalar_tac)]
    step as ⟨entry, he⟩
    rw [← he]
    rcases entry with (_ | unit) | err <;> simp [specLex, string_escape.specUnit]
    split
    · simp [show ¬ unit.next.val ≤ stop.val by scalar_tac]
    · rw [ite_eq_left (show unit.next.val ≤ stop.val by scalar_tac)]
      cases hv : unit.value with
      | none => simp [specDecoded, specUnits, StringUnit.units]
      | some value =>
        step as ⟨units, hu⟩
        simp [specDecoded, hu, StringUnit.units]

theorem replay_string_unit_bounds (src : Slice U8) (pos stop : Usize) (quote : StringQuote) :
    replay_string_unit src pos stop quote ⦃ r => ∀ a, r = some a →
      pos.val < a.next.val ∧ a.next.val ≤ stop.val ∧ a.next.val ≤ (specSource src).length ∧
      ∀ b ∈ specUnits a.units, b < 0x10000 ⦄ := by
  apply WP.spec_mono (replay_string_unit_spec src pos stop quote)
  rintro _ h a rfl
  obtain ⟨u, hu, hd⟩ := Option.map_eq_some_iff.mp h.symm
  obtain ⟨hc, hb⟩ := replayStringUnit_some.mp hu
  have hv := stringCharacter_valid hc
  obtain ⟨hunits, hnext⟩ := Prod.mk.inj hd
  rw [← hnext, ← hunits]
  exact ⟨hv.1, hb, hv.2.1, fun _ h => hv.units_lt h⟩

end seedbed_typescript.scanner.string
