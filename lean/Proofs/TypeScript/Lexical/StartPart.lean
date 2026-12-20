import Proofs.TypeScript.Lexical.IdentifierClass
open Aeneas Aeneas.Std Result

namespace Spec.TypeScript

private theorem idStart_subset : idStartRanges.all (fun r =>
    idContinueRanges.any (fun s => s.1 ≤ r.1 && r.2 ≤ s.2)) = true := by decide +kernel

theorem identifierPartCode_of_start {code : Nat} (h : identifierStartCode code = true) :
    identifierPartCode code = true := by
  rw [identifierStartCode_eq] at h
  rw [identifierPartCode_eq]
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ((hd | rfl) | hr)
  · exact .inl hd
  · exact .inr (by decide +kernel)
  · right
    have hs := idStart_subset
    simp only [List.all_eq_true, inRanges, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      at hs hr ⊢
    obtain ⟨r, hr, hlo, hhi⟩ := hr
    obtain ⟨s, hm, ha, hb⟩ := hs r hr
    exact ⟨s, hm, Nat.le_trans ha hlo, Nat.le_trans hhi hb⟩

end Spec.TypeScript

namespace seedbed_typescript.scanner.identifier

theorem is_identifier_part_of_start (code : U32) :
    is_identifier_start code ⦃ start =>
      is_identifier_part code ⦃ part => start = true → part = true ⦄ ⦄ := by
  apply WP.spec_mono (is_identifier_start_spec code)
  rintro _ rfl
  apply WP.spec_mono (is_identifier_part_spec code)
  rintro _ rfl
  exact Spec.TypeScript.identifierPartCode_of_start

end seedbed_typescript.scanner.identifier
