import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

private theorem earlier_width {before after : List Nat} {width : Nat}
    (h : [1, 2, 3, 4] = before ++ width :: after) :
    0 < width ∧ ∀ n, 0 < n → n < width → n ∈ before := by
  have hm : width ∈ [1, 2, 3, 4] := by rw [h]; simp
  simp at hm
  refine ⟨by grind, ?_⟩
  intro n hn hw
  have hs : (before ++ width :: after).Pairwise (· < ·) := by rw [← h]; decide
  have hl := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1
  have he : n ∈ [1, 2, 3, 4] := by simp; grind
  rw [h, List.mem_append, List.mem_cons] at he
  grind

private theorem decode_bounds {bs : Source} {value width : Nat} (hb : 0 < bs.length)
    (h : Lexical.decode bs = some (value, width)) :
    0 < width ∧ width ≤ bs.length ∧ value ≤ 0x10FFFF := by
  obtain ⟨before, n, after, he, hit, misses⟩ := List.findSome?_eq_some_iff.mp h
  dsimp only at hit
  split at hit
  next hs =>
    cases hit
    obtain ⟨hp, earlier⟩ := earlier_width he
    refine ⟨hp, Nat.le_of_not_gt fun hlt => ?_, ?_⟩
    · have hm := misses bs.length (earlier _ hb hlt)
      rw [List.take_of_length_le (Nat.le_of_lt hlt)] at hs
      simp [hs] at hm
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1
  · contradiction

theorem sourceCharacter_bounds {src : Source} {pos value next : Nat}
    (h : sourceCharacter src pos = .scalar value next) :
    pos < next ∧ next ≤ src.length ∧ value ≤ 0x10FFFF := by
  unfold sourceCharacter at h
  split at h
  · contradiction
  next hi =>
    split at h
    · contradiction
    next hn =>
      have hp := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hi) hn
      split at h
      next v w hw =>
        cases h
        have hb : 0 < (src.drop pos).length := by simpa using Nat.sub_pos_of_lt hp
        obtain ⟨hl, hh, hv⟩ := decode_bounds hb hw
        rw [List.length_drop, Nat.le_sub_iff_add_le (Nat.le_of_lt hp), Nat.add_comm] at hh
        exact ⟨Nat.lt_add_of_pos_right hl, hh, hv⟩
      · contradiction

end Spec.TypeScript
