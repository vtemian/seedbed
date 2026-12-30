import Proofs.PHP.Boundaries
import Proofs.PHP.Whitespace
import Spec.PHP.Echo
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial

open Spec.PHP.Initial

private theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

@[step]
theorem boundary_spec (src : Slice U8) (pos : Usize) :
    boundary src pos ⦃ r => r = Spec.PHP.Initial.boundary ((specSource src).drop pos.val) ⦄ := by
  unfold boundary
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have h : (specSource src).length ≤ pos.val := by scalar_tac
    rw [List.drop_eq_nil_of_le h]
    simp [Spec.PHP.Initial.boundary]
  have hp : pos.val < (specSource src).length := by scalar_tac
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  have byte : (specSource src)[pos.val] = b.val := by simp [specSource, hb]
  rw [boundary_step hp, byte, ← hs]
  cases s
  case true => simp
  simp only [Bool.false_eq_true, ite_false, Bool.false_or]
  split
  · simp
    exact .inl (.inl (.inl rfl))
  · simp
    exact .inl (.inl (.inr rfl))
  · simp
    exact .inl (.inr rfl)
  next h1 h2 h3 =>
    have a : b.val ≠ 43 := fun h => h1 (UScalar.eq_of_val_eq h)
    have c : b.val ≠ 42 := fun h => h2 (UScalar.eq_of_val_eq h)
    have d : b.val ≠ 59 := fun h => h3 (UScalar.eq_of_val_eq h)
    simp only [Std.bind_ok, Bool.false_eq_true, ite_false]
    step as ⟨o, ho⟩
    rw [← ho]
    cases o <;> simp [a, c, d]

@[step]
theorem letter_spec (b lower : U8) :
    letter b lower ⦃ r => r = decide (b.val ||| 32 = lower.val) ⦄ := by
  unfold letter
  simp [lift, u8_eq, UScalar.val_or]

@[step]
theorem echo_word_spec (src : Slice U8) (pos : Usize) :
    echo_word src pos ⦃ r => r = echoWord ((specSource src).drop pos.val) ⦄ := by
  unfold echo_word
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  have short : src.length < pos.val + 4 → echoWord ((specSource src).drop pos.val) = false := by
    intro h
    apply Bool.eq_false_iff.mpr
    intro hit
    have hl := echoWord_length hit
    rw [List.length_drop, len] at hl
    scalar_tac
  split
  · rw [short (by scalar_tac)]
    simp
  step as ⟨rem, hr⟩
  split
  · rw [short (by scalar_tac)]
    simp
  have room : 4 ≤ ((specSource src).drop pos.val).length := by
    rw [List.length_drop, len]
    scalar_tac
  rw [echoWord_chars room]
  step as ⟨e, he⟩
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  step as ⟨b, hb⟩
  step as ⟨j, hj⟩
  step as ⟨h, hh⟩
  step as ⟨d, hd⟩
  step as ⟨k, hk⟩
  step as ⟨o, ho⟩
  step as ⟨f, hf⟩
  apply Bool.eq_iff_iff.mpr
  simp [specSource, ha, hb, hd, hf, he, hc, hh, ho, hi, hj, hk, and_assoc]

@[step]
theorem echo_keyword_spec (src : Slice U8) (pos : Usize) :
    echo_keyword src pos ⦃ r => r = echoKeyword ((specSource src).drop pos.val) ⦄ := by
  unfold echo_keyword echoKeyword
  step as ⟨b, hb⟩
  rw [← hb]
  cases b
  · simp
  have hl := echoWord_length hb.symm
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at hl
  have hp : pos.val + 4 ≤ src.length := by scalar_tac
  simp only [ite_true, Bool.true_and]
  step as ⟨next, hn⟩
  rw [List.drop_drop, ← show next.val = pos.val + 4 by scalar_tac]
  exact boundary_spec src next

theorem echo_keyword_span (src : Slice U8) (pos : Usize) :
    echo_keyword src pos ⦃ r => r = true →
      pos.val + 4 ≤ src.length ∧ Spec.PHP.Initial.boundary ((specSource src).drop (pos.val + 4)) ⦄ := by
  apply WP.spec_mono (echo_keyword_spec src pos)
  rintro _ he rfl
  obtain ⟨word, last⟩ := Bool.and_eq_true_iff.mp he.symm
  have hl := echoWord_length word
  rw [List.length_drop, show (specSource src).length = src.length by simp [specSource]] at hl
  rw [List.drop_drop] at last
  exact ⟨by scalar_tac, last⟩

end seedbed_php.initial
