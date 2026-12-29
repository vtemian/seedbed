import Spec.CSS.Stream

namespace Spec.CSS

def pairAt (src : Source) (p a b : Nat) : Bool :=
  src[p]? == some a && src[p + 1]? == some b

def commentEnd (src : Source) (p : Nat) : Nat :=
  if h : p < src.length then
    if pairAt src p 42 47 then p + 2 else commentEnd src (p + 1)
  else p
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

def commentToken (src : Source) (p : Nat) : Option Token :=
  if pairAt src p 47 42 then some ⟨.comment, p, commentEnd src (p + 2)⟩
  else none

theorem pairAt_bound {src : Source} {p a b : Nat} (h : pairAt src p a b = true) :
    p + 2 ≤ src.length := by
  simp only [pairAt, Bool.and_eq_true, beq_iff_eq] at h
  exact (List.getElem?_eq_some_iff.mp h.2).choose

theorem commentEnd_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ commentEnd src p ∧ commentEnd src p ≤ src.length := by
  rw [commentEnd]
  split
  next lt =>
    split
    next hit => exact ⟨Nat.le_add_right _ _, pairAt_bound hit⟩
    next =>
      obtain ⟨lo, hi⟩ := commentEnd_bounds (p := p + 1) lt
      exact ⟨Nat.le_trans (Nat.le_succ _) lo, hi⟩
  · exact ⟨Nat.le_refl _, h⟩
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (Nat.lt_succ_self _)

theorem commentEnd_first {src : Source} {p q : Nat} (hp : p ≤ q) (hq : q ≤ src.length)
    (skip : ∀ i, p ≤ i → i < q → pairAt src i 42 47 = false)
    (stop : q = src.length ∨ pairAt src q 42 47 = true) :
    commentEnd src p = if q = src.length then q else q + 2 := by
  rcases Nat.eq_or_lt_of_le hp with rfl | lt
  · rw [commentEnd]
    rcases stop with rfl | hit
    · simp
    · have h : p < src.length := Nat.lt_of_succ_lt (pairAt_bound hit)
      simp [h, Nat.ne_of_lt h, hit]
  · rw [commentEnd, dite_eq_left (Nat.lt_of_lt_of_le lt hq), skip p (Nat.le_refl _) lt]
    exact commentEnd_first (p := p + 1) lt hq
      (fun i hi => skip i (Nat.le_trans (Nat.le_succ _) hi)) stop
termination_by q - p
decreasing_by exact Nat.sub_lt_sub_left lt (Nat.lt_succ_self _)

theorem commentToken_advances {src : Source} {p : Nat} {t : Token}
    (hit : commentToken src p = some t) : t.Advances src.length p := by
  unfold commentToken at hit
  split at hit
  next pair =>
    cases hit
    obtain ⟨lo, hi⟩ := commentEnd_bounds (pairAt_bound pair)
    exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) lo, hi,
      show Kind.comment ≠ .eof by decide⟩
  · contradiction

example : commentToken [47, 42, 42, 47, 42, 47] 0 = some ⟨.comment, 0, 4⟩ := by decide +kernel
example : commentToken [47, 42, 47] 0 = some ⟨.comment, 0, 3⟩ := by decide +kernel
example : commentToken [47] 0 = none := by decide

end Spec.CSS
