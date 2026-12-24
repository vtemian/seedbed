import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

variable {src : Source} {quote : StringQuote} {pos stop : Nat} {us : List StringUnit}

theorem StringSteps.bounds (h : StringSteps src quote pos stop us) :
    pos + us.length ≤ stop := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hu _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (stringCharacter_valid hu).1 _) ih

theorem StringSteps.units_lt (h : StringSteps src quote pos stop us)
    {b : Nat} (hb : b ∈ us.flatMap StringUnit.units) : b < 0x10000 := by
  induction h with
  | nil => contradiction
  | cons hu _ ih =>
    rw [List.flatMap_cons, List.mem_append] at hb
    exact hb.elim (stringCharacter_valid hu).units_lt ih

theorem StringSteps.unique (h : StringSteps src quote pos stop us)
    (he : matchBytes src stop [quote.byte] = some (stop + 1))
    {stop' : Nat} {vs : List StringUnit} (h' : StringSteps src quote pos stop' vs)
    (he' : matchBytes src stop' [quote.byte] = some (stop' + 1)) :
    stop = stop' ∧ us = vs := by
  rw [← stringCharacter_none] at he he'
  induction h generalizing stop' vs with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | cons hv _ => rw [he] at hv; cases hv
  | cons hu _ ih =>
    cases h' with
    | nil => rw [he'] at hu; cases hu
    | cons hv hs =>
      rw [hu] at hv
      cases hv
      obtain ⟨rfl, rfl⟩ := ih he hs he'
      exact ⟨rfl, rfl⟩

end Spec.TypeScript
