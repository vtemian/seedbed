import Proofs.TypeScript.Lexical.ReadCharacter
import Proofs.TypeScript.Lexical.SpaceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.space

open Spec.TypeScript

theorem u32_eq_iff (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

@[step]
theorem is_white_space_spec (value : U32) :
    is_white_space value ⦃ b => b = true ↔ value.val ∈ whiteSpaceCodes ⦄ := by
  unfold is_white_space
  split <;> try (simp only [WP.spec_ok]; decide +kernel)
  have codes : whiteSpaceCodes = [9, 11, 12, 32, 0x85, 0xA0, 0x1680] ++
      List.range' 0x2000 12 ++ [0x202F, 0x205F, 0x3000, 0xFEFF] := by decide +kernel
  split_ifs <;> simp_all [u32_eq_iff]
  all_goals repeat' apply And.intro
  all_goals first | assumption | scalar_tac

end seedbed_typescript.scanner.space
