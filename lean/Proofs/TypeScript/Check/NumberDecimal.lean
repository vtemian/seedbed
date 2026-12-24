import Proofs.TypeScript.Check.NumberShortest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.number_key.rounding

open big Spec.TypeScript.Full

theorem text_least {n : Nat} (pos : 0 < n) :
    0 < (NumberKey.decimalText n).length ∧
      10 ^ ((NumberKey.decimalText n).length - 1) ≤ n := by
  have one : 0 < (NumberKey.decimalText n).length := by
    unfold NumberKey.decimalText
    rw [List.length_map]
    exact Nat.length_repr_pos
  refine ⟨one, ?_⟩
  by_cases single : (NumberKey.decimalText n).length = 1
  · rw [single]
    exact pos
  · refine Nat.not_lt.mp fun lt => ?_
    have := (text_length (k := (NumberKey.decimalText n).length - 1) (by scalar_tac)).mpr lt
    scalar_tac

theorem text_over (n : Nat) : n < 10 ^ (NumberKey.decimalText n).length := by
  have one : 0 < (NumberKey.decimalText n).length := by
    unfold NumberKey.decimalText
    rw [List.length_map]
    exact Nat.length_repr_pos
  exact (text_length one).mp (Nat.le_refl _)

theorem guessed_under {u : Nat} : Under u (NumberKey.guess u + 1) := by
  unfold Under NumberKey.guess NumberKey.magnitude
  have over := text_over u
  obtain ⟨one, least⟩ := text_least denominator_pos
  generalize (NumberKey.decimalText u).length = l at *
  generalize (NumberKey.decimalText NumberKey.denominator).length = m at *
  have exponents : l + (-(Int.ofNat l - Int.ofNat m + 1)).toNat =
      (m - 1) + (Int.ofNat l - Int.ofNat m + 1).toNat := by
    clear over least
    simp only [Int.ofNat_eq_natCast]
    scalar_tac
  calc u * down (Int.ofNat l - Int.ofNat m + 1)
      < 10 ^ l * down (Int.ofNat l - Int.ofNat m + 1) :=
        Nat.mul_lt_mul_of_pos_right over (ten_pos _)
    _ = 10 ^ (m - 1) * up (Int.ofNat l - Int.ofNat m + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add, exponents]
    _ ≤ _ := Nat.mul_le_mul_right _ least

theorem grow {b c k p : Nat} (h : 2 ^ c ≤ b) (le : p ≤ c * k) : 2 ^ p ≤ b ^ k := by
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) le) ?_
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h k

theorem shrink {b c k p : Nat} (h : b ≤ 2 ^ c) (le : c * k ≤ p) : b ^ k ≤ 2 ^ p := by
  refine Nat.le_trans (Nat.pow_le_pow_left h k) ?_
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) le

def longest : Nat := 700

def broadest : Nat := 359

def narrowest : Nat := 268

theorem guessed_near {u : Nat} (h : u < 2 ^ NumberKey.ceiling) :
    -360 ≤ NumberKey.guess u ∧ NumberKey.guess u ≤ 440 ∧
      (NumberKey.decimalText u).length ≤ longest := by
  have a : (NumberKey.decimalText u).length ≤ longest :=
    (text_length (by decide)).mpr
      (Nat.lt_of_lt_of_le h (grow (c := 3) (by decide) (by decide)))
  have b : (NumberKey.decimalText NumberKey.denominator).length ≤ broadest :=
    (text_length (by decide)).mpr
      (Nat.lt_of_lt_of_le denominator_lt (grow (c := 3) (by decide) (by decide)))
  have c : narrowest < (NumberKey.decimalText NumberKey.denominator).length := by
    refine Nat.not_le.mp fun le => ?_
    refine absurd ((text_length (by decide)).mp le) (Nat.not_lt.mpr ?_)
    rw [denominator_eq]
    exact shrink (c := 4) (by decide) (by rw [places_eq]; decide)
  unfold NumberKey.guess NumberKey.magnitude
  simp only [Int.ofNat_eq_natCast]
  have eq : longest = 700 := rfl
  have eq1 : broadest = 359 := rfl
  have eq2 : narrowest = 268 := rfl
  refine ⟨?_, ?_, a⟩ <;> scalar_tac

theorem denominator_low : NumberKey.denominator < 2 ^ NumberKey.ceiling := by
  rw [denominator_eq]
  exact Nat.pow_lt_pow_right (by decide) (by rw [places_eq]; decide)

theorem leading_spec {target : Big} {u : Nat} (h : Units target u) :
    leading target ⦃ r => r.val = NumberKey.leading u ∧ Under u (r.val + 1) ∧ -400 ≤ r.val + 1 ∧
      r.val + 1 ≤ 450 ⦄ := by
  rw [leading]
  obtain ⟨low, high, size⟩ := guessed_near h.lt
  apply WP.spec_bind denominator_spec
  intro bottom hb
  apply WP.spec_bind (length_spec h.is h.lt)
  rintro i ⟨i0, hi⟩
  apply WP.spec_bind (length_spec hb denominator_low)
  rintro j ⟨j0, hj⟩
  have hi1 : i.val = NumberKey.magnitude u := by
    unfold NumberKey.magnitude
    rw [← hi]
    exact (Int.toNat_of_nonneg i0).symm
  have hj1 : j.val = NumberKey.magnitude NumberKey.denominator := by
    unfold NumberKey.magnitude
    rw [← hj]
    exact (Int.toNat_of_nonneg j0).symm
  have diff : i.val - j.val = NumberKey.guess u := by rw [hi1, hj1, NumberKey.guess]
  have gap : (i - j) ⦃ r => r.val = NumberKey.guess u ⦄ := by
    rw [← diff] at low high ⊢
    clear diff hi1 hj1 hi hj hb h size
    step as ⟨r, hr⟩
    exact hr
  apply WP.spec_bind gap
  intro start hg
  have near : Near start.val := by
    rw [hg]
    constructor <;> scalar_tac
  apply WP.spec_bind (lowered h)
  intro b hb1
  apply WP.spec_bind (neg_spec near)
  intro i2 hi2
  have spec := tens_spec hb1 i2 (by
    rw [hi2]
    exact fits_top (scaled_lt (c := 4098) h.lt near.down (by decide)) (by decide))
  rw [hi2] at spec
  apply WP.spec_bind spec
  intro over ho
  apply WP.spec_bind (lift_spec hb start near denominator_lt (by decide))
  intro under hu
  apply WP.spec_bind (less_spec ho hu)
  rintro _ rfl
  unfold NumberKey.leading NumberKey.ratio
  dsimp only
  rw [← hg]
  by_cases lt : u * down start.val < NumberKey.denominator * up start.val
  · rw [decide_eq_true lt, ite_eq_left lt]
    simp only [↓reduceIte]
    apply WP.spec_mono (before_spec near)
    intro r hr
    have back : r.val + 1 = start.val := by rw [hr]; exact Int.sub_add_cancel _ _
    rw [back]
    refine ⟨hr, lt, ?_, ?_⟩ <;> rw [hg] <;> scalar_tac
  · rw [decide_eq_false lt, ite_eq_right lt]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · rw [hg]
      exact guessed_under
    · rw [hg]
      scalar_tac
    · rw [hg]
      scalar_tac

theorem rounded_spec {n d : Nat} {num den : Big} (hn : Is num n) (hd : Is den d) (fit : Fits n d) :
    rounded num den ⦃ r => match r with
      | .Zero => NumberKey.roundedUnits n d = 0
      | .Infinite => NumberKey.roundedUnits n d ≠ 0 ∧ 2 ^ NumberKey.ceiling ≤ NumberKey.roundedUnits n d
      | .Finite s => NumberKey.roundedUnits n d ≠ 0 ∧ NumberKey.roundedUnits n d < 2 ^ NumberKey.ceiling ∧
        Found s.value s.scale (NumberKey.shortest (NumberKey.roundedUnits n d) 16
          (NumberKey.leading (NumberKey.roundedUnits n d))) ⦄ := by
  rw [rounded]
  apply WP.spec_bind (units_spec hn hd fit)
  intro target ht
  generalize NumberKey.roundedUnits n d = u at *
  apply WP.spec_bind one_spec
  intro one h1
  apply WP.spec_bind (less_spec ht h1)
  rintro _ rfl
  by_cases zero : u < 1
  · rw [decide_eq_true zero]
    simp only [↓reduceIte, WP.spec_ok]
    exact Nat.lt_one_iff.mp zero
  · rw [decide_eq_false zero]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have some_ : u ≠ 0 := fun eq => zero (Nat.lt_one_iff.mpr eq)
    have power : (2098#i128).val.toNat = NumberKey.ceiling := rfl
    have spec := doubled_spec h1 2098#i128 (by
      rw [Nat.one_mul, power]
      exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (m := NumberKey.ceiling) (n := NumberKey.ceiling + 1)
        (by decide) (by decide)) (top_ge (by decide)))
    rw [Nat.one_mul, power] at spec
    apply WP.spec_bind spec
    intro limit hl
    apply WP.spec_bind (less_spec ht hl)
    intro fits hfits
    rw [hfits]
    by_cases lt : u < 2 ^ NumberKey.ceiling
    · rw [decide_eq_true (by exact lt)]
      simp only [↓reduceIte]
      have units : Units target u := ⟨ht, lt⟩
      apply WP.spec_bind (leading_spec units)
      rintro start ⟨hs, under, low, high⟩
      apply WP.spec_bind (shortest_spec units under low high)
      intro shown hshown
      rw [hs] at hshown
      exact (WP.spec_ok _).mpr ⟨some_, lt, hshown⟩
    · rw [decide_eq_false (by exact lt)]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨some_, Nat.not_lt.mp lt⟩

end seedbed_typescript.check.number_key.rounding
