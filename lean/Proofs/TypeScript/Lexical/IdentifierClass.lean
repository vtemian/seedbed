import Proofs.TypeScript.Lexical.RangeChunks
import Proofs.TypeScript.Lexical.SpaceClass
import Spec.TypeScript.Lexical.IdentifierClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.identifier

open Spec.TypeScript

@[step]
theorem ascii_start_spec (code : U32) :
    ascii_start code ⦃ r => r = Initial.nameStart code.val ⦄ := by
  unfold ascii_start
  repeat' split
  all_goals simp_all [Initial.nameStart, space.u32_eq_iff]
  all_goals first | decide | exact ⟨by assumption, by assumption⟩

@[step]
theorem is_identifier_start_spec (code : U32) :
    is_identifier_start code ⦃ r => r = identifierStartCode code.val ⦄ := by
  unfold is_identifier_start identifierStartCode
  split
  · rw [ite_eq_left (show code.val < 128 by scalar_tac)]
    exact ascii_start_spec code
  · rw [ite_eq_right (show ¬ code.val < 128 by scalar_tac)]
    step as ⟨ranges, ht, he⟩
    rw [← he]
    exact in_ranges_spec ranges code ht

@[step]
theorem is_identifier_part_spec (code : U32) :
    is_identifier_part code ⦃ r => r = identifierPartCode code.val ⦄ := by
  unfold is_identifier_part identifierPartCode
  split
  · rw [ite_eq_left (show code.val < 128 by scalar_tac)]
    step as ⟨start, hs⟩
    rw [Initial.namePart, ← hs]
    split_ifs <;> simp_all [Initial.digit]
  · rw [ite_eq_right (show ¬ code.val < 128 by scalar_tac)]
    step as ⟨ranges, ht, he⟩
    rw [← he]
    exact in_ranges_spec ranges code ht

end seedbed_typescript.scanner.identifier
