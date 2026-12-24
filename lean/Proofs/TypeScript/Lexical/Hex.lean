import Proofs.TypeScript.Source
import Spec.TypeScript.Lexical.Escape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.escape

def specHex (h : HexRun) : Spec.TypeScript.HexRun := ⟨h.value.val, h.next.val⟩

@[step]
theorem hex_digit_spec (byte : U8) :
    hex_digit byte ⦃ r => r.map (·.val) = Spec.TypeScript.hexDigit byte.val ⦄ := by
  have := core.convert.num.FromU32U8.from_val_eq byte
  unfold hex_digit
  simp only [lift]
  repeat' split
  all_goals try step as ⟨digit, hd⟩
  all_goals simp [Spec.TypeScript.hexDigit]
  all_goals try split_ifs
  all_goals scalar_tac

end seedbed_typescript.scanner.escape
