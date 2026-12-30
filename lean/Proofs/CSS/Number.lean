import Proofs.CSS.Marker
import Spec.CSS.Number
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem afterSign_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ afterSign src p ∧ afterSign src p ≤ src.length := by
  simp only [afterSign]
  split
  · exact peek_bounds h
  · exact ⟨Nat.le_refl _, h⟩

theorem withDigits_bounds {src : Source} {p q : Nat} (lo : p ≤ q) (hi : q ≤ src.length) :
    p ≤ withDigits src p q ∧ withDigits src p q ≤ src.length := by
  obtain ⟨a, b⟩ := runEnd_bounds hi .digits
  simp only [withDigits]
  split
  · exact ⟨Nat.le_trans lo a, b⟩
  · exact ⟨Nat.le_refl _, Nat.le_trans lo hi⟩

theorem fractionEnd_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ fractionEnd src p ∧ fractionEnd src p ≤ src.length := by
  obtain ⟨a, b⟩ := peek_bounds h
  simp only [fractionEnd]
  split
  · exact withDigits_bounds a b
  · exact ⟨Nat.le_refl _, h⟩

theorem exponentEnd_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ exponentEnd src p ∧ exponentEnd src p ≤ src.length := by
  obtain ⟨a, b⟩ := peek_bounds h
  obtain ⟨c, d⟩ := afterSign_bounds b
  simp only [exponentEnd]
  split
  · exact withDigits_bounds (Nat.le_trans a c) d
  · exact ⟨Nat.le_refl _, h⟩

theorem numberEnd_progress {src : Source} {p q : Nat} (hit : numberEnd src p = some q) :
    p < q ∧ q ≤ src.length := by
  have hp : p < src.length := by
    apply Nat.lt_of_not_ge
    intro he
    have hs : afterSign src p = p := by rw [afterSign, peek_end he]; rfl
    have hd : runEnd src p .digits = p := by rw [runEnd_step, runPoint, peek_end he]; rfl
    have hf : fractionEnd src p = p := by rw [fractionEnd, peek_end he]; rfl
    simp [numberEnd, hs, hd, hf] at hit
  obtain ⟨a, b⟩ := afterSign_bounds hp.le
  have c := (runEnd_bounds b .digits).2
  obtain ⟨u, v⟩ := exponentEnd_bounds (fractionEnd_bounds c).2
  simp only [numberEnd] at hit
  split at hit
  next digits =>
    cases hit
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a digits) u, v⟩
  · contradiction

end Spec.CSS

namespace seedbed_css.number

@[step]
theorem after_sign_spec (src : Slice U8) (p : Usize) :
    after_sign src p ⦃ r => r.val = Spec.CSS.afterSign (specSource src) p.val ⦄ := by
  unfold after_sign Spec.CSS.afterSign
  step as ⟨s, hs⟩
  simp only [← hs, specScalar]
  split
  next h => simp [show s.value.val = 43 by rw [h]; rfl]
  next h => simp [show s.value.val = 45 by rw [h]; rfl]
  · have hn : (s.value.val == 43 || s.value.val == 45) = false := by
      simp_all [u32_eq_iff]
      exact ⟨by assumption, by assumption⟩
    simp [hn]

@[step]
theorem with_digits_spec (src : Slice U8) (p q : Usize) :
    with_digits src p q ⦃ r => r.val = Spec.CSS.withDigits (specSource src) p.val q.val ⦄ := by
  unfold with_digits Spec.CSS.withDigits
  step as ⟨s, hs⟩
  simp only [run.specRun] at hs
  rw [← hs]
  split <;> simp_all

@[step]
theorem fraction_end_spec (src : Slice U8) (p : Usize) :
    fraction_end src p ⦃ r => r.val = Spec.CSS.fractionEnd (specSource src) p.val ⦄ := by
  unfold fraction_end Spec.CSS.fractionEnd
  step as ⟨s, hs⟩
  have dot : s.value = 46#u32 ↔ s.value.val = 46 := u32_eq_iff _ _
  simp only [← hs, dot, show (specScalar s).value = s.value.val from rfl]
  split
  · exact with_digits_spec src p s.next
  · simp

@[step]
theorem exponent_end_spec (src : Slice U8) (p : Usize) :
    exponent_end src p ⦃ r => r.val = Spec.CSS.exponentEnd (specSource src) p.val ⦄ := by
  unfold exponent_end Spec.CSS.exponentEnd
  step as ⟨s, hs⟩
  simp only [← hs, specScalar]
  split
  case h_3 =>
    have hn : (s.value.val == 69 || s.value.val == 101) = false := by
      simp_all [u32_eq_iff]
      exact ⟨by assumption, by assumption⟩
    simp [hn]
  all_goals
    rename_i h
    simp
    rw [ite_eq_left (by rw [h]; first | exact Or.inl rfl | exact Or.inr rfl)]
    step as ⟨q, hq⟩
    rw [← hq]
    exact with_digits_spec src p q

@[step]
theorem number_end_spec (src : Slice U8) (p : Usize) :
    number_end src p ⦃ r => r.map (·.val) = Spec.CSS.numberEnd (specSource src) p.val ⦄ := by
  unfold number_end Spec.CSS.numberEnd
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp only [run.specRun] at hb
  simp only [← ha, ← hb, ← hc]
  split
  · step as ⟨d, hd⟩
    simp_all
  · simp_all

end seedbed_css.number
