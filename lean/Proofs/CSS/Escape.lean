import Proofs.CSS.Identifier
import Spec.CSS.Escape
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem hexDigit_lt {c d : Nat} (h : hexDigit c = some d) : d < 16 := by
  unfold hexDigit at h
  split_ifs at h <;> simp_all <;> scalar_tac

theorem hexTail_bounds {src : Source} {p : Nat} (hp : p ≤ src.length) (v left : Nat) :
    p ≤ (hexTail src p v left).next ∧ (hexTail src p v left).next ≤ src.length := by
  induction left generalizing p v with
  | zero => exact ⟨Nat.le_refl _, hp⟩
  | succ left ih =>
    rw [hexTail]
    split
    · exact ⟨Nat.le_refl _, hp⟩
    next d hd =>
      have h : p < src.length := by
        apply Nat.lt_of_not_ge
        intro he
        rw [peek_end he] at hd
        contradiction
      obtain ⟨lo, hi⟩ := peek_progress h
      obtain ⟨a, b⟩ := ih hi (v * 16 + d)
      exact ⟨Nat.le_trans lo.le a, b⟩

theorem readEscaped_progress {src : Source} {p : Nat} (h : p < src.length) :
    p < (readEscaped src p).next ∧ (readEscaped src p).next ≤ src.length := by
  have hn := mt (@peek_zero src p).mp (Nat.not_le_of_lt h)
  obtain ⟨lo, hi⟩ := peek_progress h
  unfold readEscaped
  dsimp only
  split
  · rw [ite_eq_right hn]
    exact ⟨lo, hi⟩
  next d _ =>
    obtain ⟨a, b⟩ := hexTail_bounds hi d 5
    have mid := Nat.lt_of_lt_of_le lo a
    split
    next hw =>
      have hh : (hexTail src (peek src p).next d 5).next < src.length := by
        apply Nat.lt_of_not_ge
        intro he
        rw [peek_end he] at hw
        contradiction
      obtain ⟨i, j⟩ := peek_progress hh
      exact ⟨Nat.lt_trans mid i, j⟩
    · exact ⟨mid, b⟩

end Spec.CSS

namespace seedbed_css.escape

@[step]
theorem whitespace_spec (c : U32) :
    whitespace c ⦃ r => r = Spec.CSS.whitespace c.val ⦄ := by
  unfold whitespace
  split <;> simp only [WP.spec_ok]
  · rfl
  · rfl
  · rfl
  · simp_all [Spec.CSS.whitespace, u32_eq_iff]
    exact ⟨by assumption, by assumption, by assumption⟩

@[step]
theorem hex_digit_spec (c : U32) :
    hex_digit c ⦃ r => r.map (·.val) = Spec.CSS.hexDigit c.val ⦄ := by
  unfold hex_digit
  repeat' split
  all_goals try step as ⟨d, hd⟩
  all_goals simp [Spec.CSS.hexDigit]
  all_goals try split_ifs
  all_goals scalar_tac

theorem hex_tail_loop_spec (src : Slice U8) (p : Usize) (v : U32) (left : Usize)
    (hl : left.val ≤ 5) (hv : v.val < 16 ^ (6 - left.val)) :
    hex_tail_loop src p v left ⦃ r => Spec.CSS.Scalar.mk r.2.val r.1.val =
      Spec.CSS.hexTail (specSource src) p.val v.val left.val ⦄ := by
  unfold hex_tail_loop
  split
  · rw [show left.val = left.val - 1 + 1 by scalar_tac, Spec.CSS.hexTail]
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    simp only [← hs, specScalar, ← ho]
    cases o with
    | none => simp
    | some d =>
      have hd := Spec.CSS.hexDigit_lt (d := d.val) ho.symm
      have hb : 16 ^ (6 - left.val) ≤ 16 ^ 5 := Nat.pow_le_pow_right (by decide) (by scalar_tac)
      have hm : v.val < 0x100000 := Nat.lt_of_lt_of_le hv hb
      step as ⟨prod, hp⟩
      step as ⟨n, hn⟩
      step as ⟨rest, hr⟩
      have hnext : n.val < 16 ^ (6 - rest.val) := by
        rw [show 6 - rest.val = (6 - left.val) + 1 by scalar_tac, Nat.pow_succ]
        scalar_tac
      apply WP.spec_mono (hex_tail_loop_spec src s.next n rest (by scalar_tac) hnext)
      intro r h
      rw [h, hr, hn, hp]
      rfl
  · rw [show left.val = 0 by scalar_tac, Spec.CSS.hexTail]
    simp
termination_by left.val
decreasing_by scalar_decr_tac

theorem hex_tail_spec (src : Slice U8) (p : Usize) (v : U32) (hv : v.val < 16) :
    hex_tail src p v ⦃ r => specScalar r = Spec.CSS.hexTail (specSource src) p.val v.val 5 ⦄ := by
  unfold hex_tail
  step with hex_tail_loop_spec src p v 5#usize (by decide) hv as ⟨j, c, he⟩
  exact he

@[step]
theorem escape_value_spec (c : U32) :
    escape_value c ⦃ r => r.val = Spec.CSS.escapeValue c.val ⦄ := by
  unfold escape_value
  repeat' split
  all_goals simp [Spec.CSS.escapeValue, Spec.Lexical.scalar_value]
  all_goals scalar_tac

@[step]
theorem read_escaped_spec (src : Slice U8) (p : Usize) :
    read_escaped src p ⦃ r => specScalar r = Spec.CSS.readEscaped (specSource src) p.val ⦄ := by
  unfold read_escaped Spec.CSS.readEscaped
  step as ⟨first, hf⟩
  step as ⟨o, ho⟩
  simp only [← hf, specScalar, ← ho]
  cases o with
  | none =>
    simp only [Option.map_none, u32_eq_iff]
    split
    · next h => simp [h]
    · next h => simp [show first.value.val ≠ 0 from h]
  | some d =>
    have hd := Spec.CSS.hexDigit_lt (d := d.val) ho.symm
    step with hex_tail_spec src first.next d hd as ⟨raw, hr⟩
    step as ⟨last, hl⟩
    step as ⟨v, hv⟩
    step as ⟨b, hb⟩
    simp only [Option.map_some, ← hr, specScalar, ← hl, ← hb]
    cases b <;> simp [hv]

end seedbed_css.escape
