import Spec.PHP.Boundaries

namespace Spec.PHP

theorem tagGap_bytes (src : Source) :
    tagGap src = if src.isEmpty then some 0
      else if byteIs src 0 32 || byteIs src 0 9 then some 1
      else if newline src = 0 then none else some (newline src) := by
  cases src with
  | nil => rfl
  | cons c cs =>
    by_cases h : c = 32
    · subst c
      rfl
    by_cases t : c = 9
    · subst c
      rfl
    simp [tagGap, byteIs, readByte, h, t]

theorem tagGap_bound {src : Source} {n : Nat} (h : tagGap src = some n) :
    n ≤ 2 ∧ n ≤ src.length := by
  unfold tagGap at h
  split at h
  · cases h
    decide
  · cases h
    simp
  · cases h
    simp
  · split at h
    · contradiction
    · cases h
      exact newline_bound _

def phpWord (src : Source) : Bool :=
  (byteIs src 2 80 || byteIs src 2 112) && (byteIs src 3 72 || byteIs src 3 104) &&
    (byteIs src 4 80 || byteIs src 4 112)

theorem phpWord_length {src : Source} (h : phpWord src) : 5 ≤ src.length := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2 with h | h <;> exact byteIs_lt h

theorem opening_bytes (src : Source) :
    opening src = if byteIs src 0 60 && byteIs src 1 63 then
      if byteIs src 2 61 then some (.echo, 3)
      else if phpWord src then (tagGap (src.drop 5)).map fun n => (.php, 5 + n)
      else none
    else none := by
  match src with
  | [] | [_] | [_, _] => simp [opening, phpWord, byteIs, readByte]
  | a :: b :: c :: rest =>
    by_cases ha : a = 60
    · subst a
      by_cases hb : b = 63
      · subst b
        by_cases hc : c = 61
        · subst c
          rfl
        match rest with
        | [] | [_] | _ :: _ :: _ => simp [opening, phpWord, byteIs, readByte, hc]
      · simp [opening, byteIs, readByte, hb]
    · simp [opening, byteIs, readByte, ha]

theorem opening_progress {src : Source} {k : Opening} {n : Nat} (h : opening src = some (k, n)) :
    3 ≤ n ∧ n ≤ src.length := by
  rw [opening_bytes] at h
  split at h
  · split at h
    next he =>
      cases h
      exact ⟨Nat.le_refl _, byteIs_lt he⟩
    split at h
    next hw =>
      obtain ⟨gap, hg, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hi := (tagGap_bound hg).2
      rw [List.length_drop] at hi
      exact ⟨Nat.le_trans (by decide : 3 ≤ 5) (Nat.le_add_right _ _),
        Nat.le_trans (Nat.add_le_add_left hi 5) (Nat.le_of_eq (Nat.add_sub_of_le (phpWord_length hw)))⟩
    next => contradiction
  · contradiction

end Spec.PHP
