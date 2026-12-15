import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem byte_plus_eq (source : Slice U8) (pos offset : Usize) :
    check.byte_plus source pos offset ⦃ b =>
      b.val = Spec.Check.byteAt (parser.specSrc source) (pos.val + offset.val) ⦄ := by
  unfold check.byte_plus
  dsimp only
  split
  next h1 =>
    step as ⟨i2, hi2⟩
    split
    next h2 =>
      step as ⟨i3, hi3⟩
      step as ⟨b, hb⟩
      rw [byteAt_eq, hb, List.getElem!_eq_getElem?_getD, <- hi3]
      have h' : i3.val < source.val.length := by scalar_tac
      simp [List.getElem?_eq_getElem h']
    next h2 =>
      simp only [WP.spec_ok]
      rw [byteAt_eq]
      have h' : source.val.length ≤ pos.val + offset.val := by scalar_tac
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h']
  next h1 =>
    simp only [WP.spec_ok]
    rw [byteAt_eq]
    have h' : source.val.length ≤ pos.val + offset.val := by scalar_tac
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h']

theorem is_hex_digit_eq (byte : U8) :
    check.is_hex_digit byte ⦃ b => b = Spec.Check.isHex byte.val ⦄ := by
  unfold check.is_hex_digit Spec.Check.isHex Spec.Check.isDigit
  have h1 : (48#u8 ≤ byte) ↔ 48 ≤ byte.val := by simp [UScalar.le_equiv]
  have h2 : (byte ≤ 57#u8) ↔ byte.val ≤ 57 := by simp [UScalar.le_equiv]
  have h3 : (97#u8 ≤ byte) ↔ 97 ≤ byte.val := by simp [UScalar.le_equiv]
  have h4 : (byte ≤ 102#u8) ↔ byte.val ≤ 102 := by simp [UScalar.le_equiv]
  have h5 : (65#u8 ≤ byte) ↔ 65 ≤ byte.val := by simp [UScalar.le_equiv]
  have h6 : (byte ≤ 70#u8) ↔ byte.val ≤ 70 := by simp [UScalar.le_equiv]
  simp only [h1, h2, h3, h4, h5, h6]
  by_cases a1 : 48 ≤ byte.val <;> by_cases a2 : byte.val ≤ 57 <;> by_cases a3 : 97 ≤ byte.val <;>
    by_cases a4 : byte.val ≤ 102 <;> by_cases a5 : 65 ≤ byte.val <;> by_cases a6 : byte.val ≤ 70 <;>
    simp [a1, a2, a3, a4, a5, a6]

end seedbed_python.checkpass
