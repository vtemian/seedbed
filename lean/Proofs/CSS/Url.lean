import Proofs.CSS.Token
import Spec.CSS.Url
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem urlItem_progress {src : Source} {p : Nat} (h : (peek src p).value ≠ 0) :
    p < (urlItem src (peek src p)).2 ∧ (urlItem src (peek src p)).2 ≤ src.length := by
  obtain ⟨lo, hi⟩ := peek_progress (Nat.lt_of_not_ge (mt peek_zero.mpr h))
  unfold urlItem
  split
  · obtain ⟨a, b⟩ := runEnd_bounds hi .spaces
    exact ⟨Nat.lt_of_lt_of_le lo a, b⟩
  split
  · obtain ⟨a, b⟩ := readEscaped_bounds hi
    exact ⟨Nat.lt_of_lt_of_le lo a, b⟩
  · exact ⟨lo, hi⟩

theorem urlTail_step (src : Source) (p : Nat) :
    urlTail src p =
      let s := peek src p
      if s.value = 0 then (false, p)
      else if s.value = 41 then (false, s.next)
      else
        let item := urlItem src s
        let rest := urlTail src item.2
        (item.1 || rest.1, rest.2) := by
  rw [urlTail]
  dsimp only
  split
  · rfl
  next h => rw [dite_eq_left (urlItem_progress h)]

theorem urlTail_bad {src : Source} {p : Nat} (live : (peek src p).value ≠ 0)
    (more : (peek src p).value ≠ 41) (bad : (urlItem src (peek src p)).1 = true) :
    urlTail src p = (true, (urlTail src (urlItem src (peek src p)).2).2) := by
  rw [urlTail_step]
  simp [live, more, bad]

theorem urlTail_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ (urlTail src p).2 ∧ (urlTail src p).2 ≤ src.length := by
  rw [urlTail_step]
  dsimp only
  split
  · exact ⟨Nat.le_refl _, h⟩
  next live =>
    split
    · obtain ⟨lo, hi⟩ := peek_progress (Nat.lt_of_not_ge (mt peek_zero.mpr live))
      exact ⟨lo.le, hi⟩
    obtain ⟨lo, hi⟩ := urlItem_progress live
    obtain ⟨a, b⟩ := urlTail_bounds hi
    exact ⟨Nat.le_trans lo.le a, b⟩
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

end Spec.CSS

namespace seedbed_css.url

@[step]
theorem forbidden_url_spec (c : U32) :
    forbidden_url c ⦃ r => r = Spec.CSS.forbiddenUrl c.val ⦄ := by
  unfold forbidden_url
  repeat' split
  all_goals simp only [WP.spec_ok]
  all_goals try rfl
  all_goals simp_all [Spec.CSS.forbiddenUrl, Spec.CSS.between, u32_eq_iff]
  all_goals first | scalar_tac | exact ⟨by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption⟩

@[step]
theorem url_item_spec (src : Slice U8) (s : input.Scalar) :
    url_item src s ⦃ r => (r.1, r.2.val) = Spec.CSS.urlItem (specSource src) (specScalar s) ⦄ := by
  unfold url_item Spec.CSS.urlItem
  step as ⟨b, hb⟩
  simp only [show (specScalar s).value = s.value.val from rfl, ← hb]
  split
  · step as ⟨q, hq⟩
    step as ⟨t, ht⟩
    simp only [run.specRun] at hq
    simp only [show (specScalar s).next = s.next.val from rfl, ← hq, ← ht]
    split
    next h =>
      have hn : t.value.val ≠ 0 := by scalar_tac
      simp [specScalar]
      apply Bool.eq_iff_iff.mpr
      simp [u32_eq_iff, hn]
    · simp [specScalar, show t.value.val = 0 by scalar_tac]
  · step as ⟨e, he⟩
    simp only [← he]
    split
    · step as ⟨t, ht⟩
      simp [specScalar, ← ht]
    · step as ⟨f, hf⟩
      simp [specScalar, hf]

theorem url_tail_loop_spec (src : Slice U8) (p : Usize) (bad : Bool) :
    url_tail_loop src p bad ⦃ r =>
      let out := Spec.CSS.urlTail (specSource src) p.val
      (r.1, r.2.val) = (bad || out.1, out.2) ⦄ := by
  unfold url_tail_loop
  step as ⟨s, hs⟩
  have zero : s.value = 0#u32 ↔ s.value.val = 0 := u32_eq_iff _ _
  have close : s.value = 41#u32 ↔ s.value.val = 41 := u32_eq_iff _ _
  rw [Spec.CSS.urlTail_step, ← hs]
  simp only [zero, close, show (specScalar s).value = s.value.val from rfl]
  split
  · simp
  next live =>
    split
    · simp [specScalar]
    step as ⟨invalid, q, hq⟩
    have h : (Spec.CSS.peek (specSource src) p.val).value ≠ 0 := by rw [← hs]; exact live
    have bounds := Spec.CSS.urlItem_progress h
    rw [← hs, ← hq] at bounds
    obtain ⟨lo, hi⟩ := bounds
    rw [← hq, ← Bool.or_assoc]
    simpa only [Prod.mk.injEq] using url_tail_loop_spec src q (bad || invalid)
termination_by (specSource src).length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
theorem unquoted_url_spec (src : Slice U8) (p : Usize) :
    unquoted_url src p ⦃ r => (specKind r.1, r.2.val) =
      Spec.CSS.unquotedUrl (specSource src) p.val ⦄ := by
  unfold unquoted_url url_tail Spec.CSS.unquotedUrl
  step with url_tail_loop_spec as ⟨bad, stop, h, hstop⟩
  simp only [Bool.false_or] at h
  rw [← h, ← hstop]
  cases bad <;> simp [specKind]

end seedbed_css.url
