import Spec.PHP.Tags

namespace Spec.PHP

def whitespaceEnd (src : Source) (pos : Nat) : Nat :=
  pos + ((src.drop pos).takeWhile space).length

theorem whitespaceEnd_step {src : Source} {pos : Nat} (h : pos < src.length) :
    whitespaceEnd src pos = if space src[pos] then whitespaceEnd src (pos + 1) else pos := by
  unfold whitespaceEnd
  rw [List.drop_eq_getElem_cons h]
  split
  next yes =>
    rw [List.takeWhile_cons_of_pos yes, List.length_cons, Nat.add_succ, Nat.add_right_comm]
  next no => rw [List.takeWhile_cons_of_neg no]; rfl

theorem whitespace_split (src : Source) :
    ∃ rest, src = src.takeWhile space ++ rest ∧
      (∀ b ∈ src.takeWhile space, space b) ∧ (∀ b ∈ rest.head?, space b = false) := by
  induction src with
  | nil => exact ⟨[], by simp⟩
  | cons c cs ih =>
    by_cases h : space c
    · obtain ⟨rest, eq, all, last⟩ := ih
      rw [List.takeWhile_cons_of_pos h]
      exact ⟨rest, congrArg (List.cons c) eq, by simpa [h] using all, last⟩
    · rw [List.takeWhile_cons_of_neg h]
      exact ⟨c :: cs, by simp [h]⟩

theorem whitespaceEnd_longest {src run : Source} {pos : Nat} (pre : run <+: src.drop pos)
    (all : ∀ b ∈ run, space b) : pos + run.length ≤ whitespaceEnd src pos := by
  obtain ⟨rest, eq⟩ := pre
  unfold whitespaceEnd
  rw [← eq, List.takeWhile_append_of_pos all, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem whitespaceEnd_bound {src : Source} {pos : Nat} (h : pos ≤ src.length) :
    whitespaceEnd src pos ≤ src.length := by
  have hl := (List.takeWhile_prefix (l := src.drop pos) space).length_le
  rw [List.length_drop] at hl
  exact Nat.le_trans (Nat.add_le_add_left hl _) (Nat.le_of_eq (Nat.add_sub_of_le h))

theorem whitespaceEnd_progress {src : Source} {pos : Nat} (h : pos < src.length)
    (hit : space src[pos]) : pos < whitespaceEnd src pos := by
  rw [whitespaceEnd_step h, ite_eq_left hit]
  exact Nat.le_add_right (pos + 1) _

end Spec.PHP
