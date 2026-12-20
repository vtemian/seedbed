import Proofs.TypeScript.Lexical.Ranges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.unicode

open seedbed_typescript.scanner.identifier Spec.TypeScript

@[step]
theorem id_start_spec (code : U32) :
    id_start code ⦃ s => Table (natRanges s.val) ∧
      inRanges code.val (natRanges s.val) = inRanges code.val idStartRanges ⦄ := by
  unfold id_start
  repeat' split
  all_goals simp only [WP.spec_ok, Array.val_to_slice]
  · exact Selects.correct (lo := 0) (hi := 0xB85) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0xB85) (hi := 0x176E) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x176E) (hi := 0xA610) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0xA610) (hi := 0x10570) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x10570) (hi := 0x118FF) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x118FF) (hi := 0x1D7AA) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x1D7AA) (hi := 4294967296) (by decide +kernel) (by scalar_tac) (by scalar_tac)

@[step]
theorem id_continue_spec (code : U32) :
    id_continue code ⦃ s => Table (natRanges s.val) ∧
      inRanges code.val (natRanges s.val) = inRanges code.val idContinueRanges ⦄ := by
  unfold id_continue
  repeat' split
  all_goals simp only [WP.spec_ok, Array.val_to_slice]
  · exact Selects.correct (lo := 0) (hi := 0xAE6) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0xAE6) (hi := 0xF3E) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0xF3E) (hi := 0x200C) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x200C) (hi := 0xFB00) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0xFB00) (hi := 0x10D30) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x10D30) (hi := 0x11D50) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x11D50) (hi := 0x1DAA1) (by decide +kernel) (by scalar_tac) (by scalar_tac)
  · exact Selects.correct (lo := 0x1DAA1) (hi := 4294967296) (by decide +kernel) (by scalar_tac) (by scalar_tac)

end seedbed_typescript.scanner.unicode
