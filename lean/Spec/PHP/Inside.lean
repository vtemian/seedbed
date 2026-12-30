import Spec.PHP.Boundaries
import Spec.PHP.Echo
import Spec.PHP.Outside

namespace Spec.PHP.Initial

def paired (b : Nat) (rest : Source) : Bool :=
  match rest.head? with
  | none => false
  | some c => c == b || c == 61

def digit (b : Nat) : Bool := decide (48 ≤ b ∧ b ≤ 57)

def nextInside (src : Source) (pos : Nat) : Option Token :=
  if src.isEmpty then some ⟨.eof, pos, pos⟩ else (inside src).map (located pos)

theorem inside_cons {b : Nat} {rest : Source} (h : closing (b :: rest) = none) :
    inside (b :: rest) =
      if b = 43 then (if paired b rest then none else some (.plus, 1))
      else if b = 42 then (if paired b rest then none else some (.star, 1))
      else if b = 59 then some (.semicolon, 1)
      else if space b then some (.whitespace, ((b :: rest).takeWhile space).length)
      else if digit b && boundary rest then some (.integer, 1)
      else if echoKeyword (b :: rest) then some (.echo, 4)
      else none := by
  rw [inside.eq_def, h]
  by_cases plus : b = 43
  · subst b
    cases rest <;> simp [paired]
  by_cases star : b = 42
  · subst b
    cases rest <;> simp [paired]
  by_cases semi : b = 59
  · subst b
    rfl
  simp [plus, star, semi, digit, and_assoc, echoKeyword_iff]

theorem inside_bounds {src : Source} {k : Kind} {n : Nat} (hit : inside src = some (k, n)) :
    0 < n ∧ n ≤ src.length ∧ k ≠ .eof := by
  cases hc : closing src with
  | some width =>
    rw [inside.eq_def, hc] at hit
    cases hit
    obtain ⟨lo, hi⟩ := closing_progress hc
    exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) lo, hi, by decide⟩
  | none =>
    cases src with
    | nil => contradiction
    | cons b rest =>
      rw [inside_cons hc] at hit
      repeat' split at hit
      all_goals try contradiction
      all_goals cases hit
      all_goals try exact ⟨Nat.zero_lt_succ _, Nat.succ_le_succ (Nat.zero_le _), by decide⟩
      · refine ⟨?_, (List.takeWhile_prefix space).length_le, by decide⟩
        rw [List.takeWhile_cons_of_pos (by assumption)]
        exact Nat.zero_lt_succ _
      · have he : echoKeyword (b :: rest) := by assumption
        exact ⟨by decide, echoWord_length (Bool.and_eq_true_iff.mp he).1, by decide⟩

end Spec.PHP.Initial
