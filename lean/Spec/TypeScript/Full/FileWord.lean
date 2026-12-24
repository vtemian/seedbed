import Spec.TypeScript.Full.FileSignal

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

theorem replay_empty (src : Source) (pos stop : Nat) :
    (replayName src pos stop == some []) = decide (pos = stop) := by
  rw [replayName]
  split
  next h =>
    simp only [decide_eq_false (Nat.ne_of_lt h)]
    cases replayUnit src pos stop
    · rfl
    case some u =>
      simp only []
      by_cases good : pos < u.next
      · rw [dite_eq_left good]; cases replayName src u.next stop <;> rfl
      · rw [dite_eq_right good]; rfl
  · split <;> simp_all

theorem replay_step (src : Source) (pos stop expected : Nat) (tail : List Nat) :
    (replayName src pos stop == some (expected :: tail)) =
      match replayUnit src pos stop with
      | none => false
      | some u =>
        if pos < u.next then
          if u.value = expected then replayName src u.next stop == some tail else false
        else false := by
  rw [replayName]
  cases hr : replayUnit src pos stop
  · split
    · rfl
    · split <;> rfl
  case some u =>
    rw [dite_eq_left (replayUnit_some.mp hr).1]
    by_cases h : pos < u.next
    · simp only [dite_eq_left h, ite_eq_left h]
      by_cases value : u.value = expected
      · cases replayName src u.next stop <;> simp [value]
      · cases replayName src u.next stop <;> simp [value]
    · simp only [dite_eq_right h, ite_eq_right h]; rfl

end FileSignal

end Spec.TypeScript.Full
