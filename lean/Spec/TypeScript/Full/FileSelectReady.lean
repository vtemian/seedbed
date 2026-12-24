import Spec.TypeScript.Full.FileSelectRun
import Spec.TypeScript.Full.SourceFile

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {kind : FileKind} {pos : Nat} {hp : pos ≤ src.length}
  {again : Bool} {cursor : FileCursor src kind}

private theorem selectPass_notMiss (fuel : Nat) (bound : src.length - pos < fuel) :
    selectPass again pos hp cursor ≠ .error .miss := by
  induction fuel generalizing pos cursor with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel ih =>
    intro refused
    rw [selectPass] at refused
    split at refused
    · cases refused
    split at refused
    · cases refused
    split at refused
    · rename_i why _
      cases why <;> simp [atToken] at refused
    rename_i step _
    have progress := step.val.progress
    rw [step.property.2] at progress
    have room := Nat.lt_of_lt_of_le
      (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le progress.1 progress.2) progress.1)
      (Nat.le_of_lt_succ bound)
    split at refused
    · rename_i rest
      cases refused
      exact ih (hp := step.val.progress.2) (cursor := nextCursor again cursor step.val.stop) room rest
    contradiction

theorem readSourceFile_notMiss : readSourceFile src kind ≠ .error .miss := by
  intro refused
  rw [readSourceFile] at refused
  split at refused
  · cases refused
  split at refused
  · rename_i read
    cases refused
    exact firstPass_notMiss read
  split at refused
  · rename_i chosen
    cases refused
    exact selectPass_notMiss _ (Nat.lt_succ_self _) chosen
  contradiction

end Spec.TypeScript.Full
