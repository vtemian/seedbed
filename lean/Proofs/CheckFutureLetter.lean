import Proofs.ConstantName
import Spec.FutureName
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.name

open parser

theorem future_scalar_eq (code : U32) (first : U8) :
    future_scalar code first ⦃ r => r.val = Spec.Check.futureScalar code.val first.val ⦄ := by
  unfold future_scalar Spec.Check.futureScalar
  iterate 16 scalar_arm code
  exact constant_scalar_eq code first

def futureOutput (letter extra : U8) : List Nat :=
  if extra.val = 0 then [letter.val] else [letter.val, extra.val]

theorem future_pair_eq (code : U32) (first : U8) (width : Usize) :
    future_pair code first width ⦃ r =>
      (futureOutput r.1 r.2.2, r.2.1.val) = (Spec.Check.futureLetters code.val first.val, width.val) ⦄ := by
  unfold future_pair
  split
  · simp only [bind_ok, ↓reduceIte, WP.spec_ok]; rfl
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [bind_ok, ↓reduceIte, WP.spec_ok]; rfl
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [bind_ok, ↓reduceIte, WP.spec_ok]; rfl
  · simp only [bind_ok, ↓reduceIte, WP.spec_ok]; rfl
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have eq (a b : U32) : a = b ↔ a.val = b.val :=
    ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [eq] at *
  step with future_scalar_eq code first as ⟨b, hb⟩
  simp [futureOutput, Spec.Check.futureLetters, hb]
  rw [ite_eq_right (by assumption), ite_eq_right (by assumption),
    ite_eq_right (not_or.mpr ⟨by assumption, by assumption⟩)]

theorem future_letter_eq (source : Slice U8) (start : Usize) :
    future_letter source start ⦃ r =>
      (futureOutput r.1 r.2.2, r.2.1.val) = Spec.Check.futureLetter (specSrc source) start.val ⦄ := by
  unfold future_letter
  step with byte_at_getD as ⟨first, hf⟩
  split
  · have hlt : first.val < 128 := by scalar_tac
    simp only [Spec.Check.futureLetter, ← hf, hlt, ↓reduceIte]
    simp [futureOutput]
  · have high : 128 ≤ first.val := by scalar_tac
    have hp := lt_of_getD source start.val (by rw [← hf]; scalar_tac)
    have hb : 128 ≤ (source.val[start.val]!).val := by
      rw [← specSrc_getD source start.val hp, ← hf]
      exact high
    step with decode_spec_eq source start hp hb as ⟨o, ho⟩
    simp only [Spec.Check.futureLetter, ← hf, Nat.not_lt.mpr high, ↓reduceIte, ← ho]
    rcases o with _ | ⟨code, width⟩
    · simp [futureOutput]
    · exact future_pair_eq code first width

end seedbed_python.lexer.name
