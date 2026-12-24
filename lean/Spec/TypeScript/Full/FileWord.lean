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
      split
      · cases replayName src u.next stop <;> rfl
      · rfl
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
    rw [dif_pos (replayUnit_some.mp hr).1]
    by_cases h : pos < u.next
    · simp only [dif_pos h, ite_eq_left h]
      by_cases value : u.value = expected
      · cases replayName src u.next stop <;> simp [value]
      · cases replayName src u.next stop <;> simp [value]
    · rw [dif_neg h, ite_eq_right h]; rfl

end FileSignal

end Spec.TypeScript.Full
