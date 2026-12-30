import Spec.PHP.Tags

namespace Spec.PHP

def htmlEnd (src : Source) (pos : Nat) : Nat := pos + htmlWidth (src.drop pos)

def HtmlSpan (src : Source) (start stop : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ src.length ∧
  (∀ i, start ≤ i → i < stop → opening (src.drop i) = none) ∧
  (stop = src.length ∨ (opening (src.drop stop)).isSome)

theorem htmlEnd_step {src : Source} {pos : Nat} (h : pos < src.length) :
    htmlEnd src pos =
      if (opening (src.drop pos)).isSome then pos else htmlEnd src (pos + 1) := by
  unfold htmlEnd
  rw [List.drop_eq_getElem_cons h, htmlWidth]
  split
  · rfl
  · rw [Nat.add_succ, Nat.add_right_comm]

theorem htmlEnd_skip {src : Source} {pos : Nat} (h : pos < src.length) (miss : src[pos] ≠ 60) :
    htmlEnd src pos = htmlEnd src (pos + 1) := by
  have skip : ∀ tail, opening (src[pos] :: tail) = none := by
    intro tail
    simp [opening, miss]
  rw [htmlEnd_step h, List.drop_eq_getElem_cons h, skip]
  rfl

theorem htmlEnd_span {src : Source} {pos : Nat} (h : pos ≤ src.length) :
    HtmlSpan src pos (htmlEnd src pos) := by
  have len : pos + (src.drop pos).length = src.length := by
    rw [List.length_drop, Nat.add_sub_of_le h]
  unfold HtmlSpan htmlEnd
  refine ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (htmlWidth_le _) pos) (Nat.le_of_eq len)
  · intro i lo hi
    have smaller : i - pos < htmlWidth (src.drop pos) := by
      apply Nat.lt_of_add_lt_add_left
      rw [Nat.add_sub_of_le lo]
      exact hi
    have ho := before_opening smaller
    rw [List.drop_drop, Nat.add_sub_of_le lo] at ho
    exact ho
  · rcases at_opening (src.drop pos) with ends | opens
    · exact .inl (by rw [ends, len])
    · rw [List.drop_drop] at opens
      exact .inr opens

theorem HtmlSpan.unique {src : Source} {pos i j : Nat}
    (a : HtmlSpan src pos i) (b : HtmlSpan src pos j) : i = j := by
  have precedes : ∀ p q, HtmlSpan src pos p → HtmlSpan src pos q → q ≤ p := by
    intro p q hp hq
    apply Nat.le_of_not_gt
    intro h
    rcases hp.2.2.2 with he | ho
    · exact Nat.not_lt_of_ge hq.2.1 (he ▸ h)
    · rw [hq.2.2.1 p hp.1 h] at ho
      contradiction
  exact Nat.le_antisymm (precedes j i b a) (precedes i j a b)

theorem htmlEnd_progress {src : Source} {pos : Nat}
    (h : pos < src.length) (miss : opening (src.drop pos) = none) : pos < htmlEnd src pos := by
  rw [htmlEnd_step h, miss]
  exact Nat.le_add_right (pos + 1) _

end Spec.PHP
