import Spec.PHP.Tags

namespace Spec.PHP

def byteIs (src : Source) (offset byte : Nat) : Bool :=
  decide (readByte src offset = some byte)

theorem byteIs_lt {src : Source} {offset byte : Nat} (h : byteIs src offset byte) :
    offset < src.length := by
  have hit : src[offset]? = some byte := of_decide_eq_true h
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hit
  exact hlt

theorem newline_bound (src : Source) : newline src ≤ 2 ∧ newline src ≤ src.length := by
  unfold newline
  split <;> simp

theorem newline_bytes (src : Source) :
    newline src = if byteIs src 0 13 then (if byteIs src 1 10 then 2 else 1)
      else if byteIs src 0 10 then 1 else 0 := by
  match src with
  | [] => rfl
  | a :: rest =>
    by_cases ha : a = 13
    · subst a
      cases rest with
      | nil => rfl
      | cons b bs =>
        by_cases hb : b = 10
        · subst b
          rfl
        · simp [newline, byteIs, readByte, hb]
    · by_cases hb : a = 10
      · subst a
        rfl
      · simp [newline, byteIs, readByte, ha, hb]

theorem closing_bytes (src : Source) :
    closing src = if byteIs src 0 63 && byteIs src 1 62
      then some (2 + newline (src.drop 2)) else none := by
  match src with
  | [] => rfl
  | [_] => simp [closing, byteIs, readByte]
  | a :: b :: rest =>
    by_cases ha : a = 63
    · subst a
      by_cases hb : b = 62
      · subst b
        rfl
      · simp [closing, byteIs, readByte, hb]
    · simp [closing, byteIs, readByte, ha]

theorem closing_progress {src : Source} {n : Nat} (h : closing src = some n) :
    2 ≤ n ∧ n ≤ src.length := by
  unfold closing at h
  split at h
  next rest =>
    cases h
    exact ⟨Nat.le_add_right _ _, by
      rw [Nat.add_comm]
      exact Nat.add_le_add_right (newline_bound rest).2 2⟩
  next => contradiction

end Spec.PHP
