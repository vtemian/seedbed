import Proofs.CheckComplexSem
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem is_imaginary_eq (source : Slice U8) (range : text.TextRange) :
    check.is_imaginary source range ⦃ b =>
      b = Spec.Check.isImaginary (specSrc source) (specSpan range) ⦄ := by
  have hl : source.len.val = source.val.length := Slice.len_val source
  have hsl : (specSrc source).length = source.val.length := by simp [specSrc]
  unfold check.is_imaginary
  split
  next h1 =>
    have h1' : range.start.val < range.«end».val := by scalar_tac
    dsimp only
    split
    next h2 =>
      have h2' : range.«end».val ≤ source.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hb : Spec.Check.byteAt (specSrc source) (range.«end».val - 1) = i2.val := by
        have hlt : range.«end».val - 1 < source.val.length := by scalar_tac
        rw [byteAt_eq, hi2]
        simp [hi1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      split
      next h3 =>
        have e : i2.val = 106 := by scalar_tac
        simp only [WP.spec_ok]
        simp [Spec.Check.isImaginary, specSpan, h1', h2', hb, e, hsl]
      next h3 =>
        step as ⟨i3, hi3⟩
        have e : i2.val ≠ 106 := fun h => h3 (by scalar_tac)
        have e3 : i3.val = i2.val := by rw [hi3, hi2]
        have e' : i3.val ≠ 106 := by rw [e3]; exact e
        have h74 : (i3 = 74#u8) ↔ i3.val = 74 := by
          constructor <;> intro h <;> scalar_tac
        simp [Spec.Check.isImaginary, specSpan, h1', h2', hb, hsl, ← e3, h74]
        by_cases h : i3.val = 74 <;> simp [h, e']
    next h2 =>
      simp only [WP.spec_ok]
      have h2' : ¬ range.«end».val ≤ source.val.length := by scalar_tac
      simp [Spec.Check.isImaginary, specSpan, hsl, h2']
  next h1 =>
    simp only [WP.spec_ok]
    have h1' : ¬ range.start.val < range.«end».val := by scalar_tac
    simp [Spec.Check.isImaginary, specSpan, h1']

end seedbed_python.checkpass
