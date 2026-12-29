import Proofs.Parser.MemoRow
import Spec.UnicodeName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem unicode_value_eq (word : U128) :
    check.unicode_value word ⦃ r => r.val = Spec.Check.unicodeValue word.val ⦄ := by
  rw [Spec.Check.unicodeValue_mod]
  unfold check.unicode_value
  step*
  simp only [*, BitVec.toLEBytes, Nat.reduceSub, Nat.reduceGT, ↓reduceIte,
    List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [parser.val_byte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, UScalar.bv_toNat]
  scalar_tac

end seedbed_python.checkpass
