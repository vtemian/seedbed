import Proofs.TypeScript.Lexical.SpaceClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.space

open Spec.TypeScript

@[step]
theorem scan_line_terminator_spec (src : Slice U8) (pos : Usize) :
    scan_line_terminator src pos ⦃ r => r.map (·.val) = lineTerminator (specSource src) pos.val ⦄ := by
  unfold scan_line_terminator lineTerminator matchScalar
  step as ⟨entry, h⟩
  rw [← h]
  rcases entry with ((_ | s) | e) <;> simp [utf8.specCharacter, lineTerminatorCodes]
  split <;> simp_all [u32_eq_iff]
  all_goals first | decide | exact ⟨by assumption, by assumption, by assumption, by assumption⟩

end seedbed_typescript.scanner.space
