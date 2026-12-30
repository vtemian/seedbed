import Proofs.CSS.Token
import Spec.CSS.Quoted
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem stringNext_progress {src : Source} {p : Nat} (h : (peek src p).value ≠ 0) :
    p < stringNext src (peek src p) ∧ stringNext src (peek src p) ≤ src.length := by
  obtain ⟨lo, hi⟩ := peek_progress (Nat.lt_of_not_ge (mt peek_zero.mpr h))
  unfold stringNext
  split
  · obtain ⟨a, b⟩ := readEscaped_bounds hi
    exact ⟨Nat.lt_of_lt_of_le lo a, b⟩
  · exact ⟨lo, hi⟩

theorem stringTail_step (src : Source) (p quote : Nat) :
    stringTail src p quote =
      let s := peek src p
      if s.value = 0 then (.string, p)
      else if s.value = quote then (.string, s.next)
      else if s.value = 10 then (.badString, p)
      else stringTail src (stringNext src s) quote := by
  rw [stringTail]
  dsimp only
  split
  · rfl
  next h => rw [dite_eq_left (stringNext_progress h)]

theorem stringTail_bounds {src : Source} {p : Nat} (h : p ≤ src.length) (quote : Nat) :
    let out := stringTail src p quote
    p ≤ out.2 ∧ out.2 ≤ src.length ∧ out.1 ≠ .eof := by
  rw [stringTail_step]
  dsimp only
  split
  · exact ⟨Nat.le_refl _, h, by simp⟩
  next live =>
    obtain ⟨a, b⟩ := peek_progress (Nat.lt_of_not_ge (mt peek_zero.mpr live))
    split
    · exact ⟨a.le, b, by simp⟩
    split
    · exact ⟨Nat.le_refl _, h, by simp⟩
    obtain ⟨lo, hi⟩ := stringNext_progress live
    obtain ⟨u, v, k⟩ := stringTail_bounds hi quote
    exact ⟨Nat.le_trans lo.le u, v, k⟩
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

theorem stringToken_advances {src : Source} {p : Nat} {t : Token}
    (hit : stringToken src p = some t) : t.Advances src.length p := by
  have hp : p < src.length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [stringToken, peek_end he] at hit
    contradiction
  obtain ⟨a, b⟩ := peek_progress hp
  simp only [stringToken] at hit
  split at hit <;> cases hit
  obtain ⟨u, v, k⟩ := stringTail_bounds b (peek src p).value
  exact ⟨rfl, Nat.lt_of_lt_of_le a u, v, k⟩

end Spec.CSS

namespace seedbed_css.quoted

@[step]
theorem is_quote_spec (c : U32) : is_quote c ⦃ r => r = Spec.CSS.isQuote c.val ⦄ := by
  unfold is_quote
  split <;> simp only [WP.spec_ok]
  · rfl
  · rfl
  · simp_all [Spec.CSS.isQuote, u32_eq_iff]
    exact ⟨by assumption, by assumption⟩

@[step]
theorem string_next_spec (src : Slice U8) (s : input.Scalar) :
    string_next src s ⦃ r => r.val = Spec.CSS.stringNext (specSource src) (specScalar s) ⦄ := by
  unfold string_next Spec.CSS.stringNext
  have esc : s.value = 92#u32 ↔ s.value.val = 92 := u32_eq_iff _ _
  simp only [esc, show (specScalar s).value = s.value.val from rfl,
    show (specScalar s).next = s.next.val from rfl]
  split
  · step as ⟨e, he⟩
    exact congrArg Spec.CSS.Scalar.next he
  · simp

theorem string_tail_loop_spec (src : Slice U8) (p : Usize) (quote : U32) :
    string_tail_loop src p quote ⦃ r => (specKind r.1, r.2.val) =
      Spec.CSS.stringTail (specSource src) p.val quote.val ⦄ := by
  unfold string_tail_loop
  step as ⟨s, hs⟩
  have zero : s.value = 0#u32 ↔ s.value.val = 0 := u32_eq_iff _ _
  have lf : s.value = 10#u32 ↔ s.value.val = 10 := u32_eq_iff _ _
  rw [Spec.CSS.stringTail_step, ← hs]
  simp only [zero, lf, u32_eq_iff s.value quote,
    show (specScalar s).value = s.value.val from rfl, show (specScalar s).next = s.next.val from rfl]
  split
  · simp [specKind]
  next live =>
    split
    · simp [specKind]
    split
    · simp [specKind]
    step as ⟨q, hq⟩
    have h : (Spec.CSS.peek (specSource src) p.val).value ≠ 0 := by rw [← hs]; exact live
    have bounds := Spec.CSS.stringNext_progress h
    rw [← hs, ← hq] at bounds
    obtain ⟨lo, hi⟩ := bounds
    rw [← hq]
    exact string_tail_loop_spec src q quote
termination_by (specSource src).length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
theorem string_tail_spec (src : Slice U8) (p : Usize) (quote : U32) :
    string_tail src p quote ⦃ r => (specKind r.1, r.2.val) =
      Spec.CSS.stringTail (specSource src) p.val quote.val ⦄ :=
  string_tail_loop_spec src p quote

@[step]
theorem string_token_spec (src : Slice U8) (p : Usize) :
    string_token src p ⦃ r => r.map specToken = Spec.CSS.stringToken (specSource src) p.val ⦄ := by
  unfold string_token Spec.CSS.stringToken
  step as ⟨s, hs⟩
  step as ⟨b, hb⟩
  simp only [← hs, specScalar, ← hb]
  split
  · step as ⟨k, q, h⟩
    simp [specToken, ← h]
  · simp

end seedbed_css.quoted
