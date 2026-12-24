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
    cases hs : scan src pos .normal kind.mode with
    | error => simp [hs] at refused
    | ok word =>
      by_cases endFile : word.kind = .eof
      · simp [hs, endFile] at refused
      simp only [hs, dite_eq_right endFile] at refused
      cases read : selectElement again pos hp cursor with
      | error why => cases why <;> simp [read, atToken] at refused
      | ok step =>
        simp only [read] at refused
        have progress := step.val.progress
        rw [step.property.2] at progress
        have room := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le progress.1 progress.2) progress.1)
          (Nat.le_of_lt_succ bound)
        cases rest : selectPass again step.val.stop step.val.progress.2
            (nextCursor again cursor step.val.stop) with
        | ok => simp [rest] at refused
        | error why =>
          simp only [rest] at refused
          cases refused
          exact ih (hp := step.val.progress.2) (cursor := nextCursor again cursor step.val.stop) room rest

theorem readSourceFile_notMiss : readSourceFile src kind ≠ .error .miss := by
  intro refused
  rw [readSourceFile] at refused
  cases utf8 : validateUtf8 src 0 with
  | some => simp [utf8] at refused
  | none =>
    simp only [utf8] at refused
    cases read : firstPass src kind 0 (Nat.zero_le _) with
    | error why =>
      simp only [read] at refused
      cases refused
      exact firstPass_notMiss read
    | ok xs =>
      simp only [read] at refused
      cases chosen : selectPass (needsReparse xs) 0 (Nat.zero_le _) (firstCursor xs) with
      | ok => simp [chosen] at refused
      | error why =>
        simp only [chosen] at refused
        cases refused
        exact selectPass_notMiss _ (Nat.lt_succ_self _) chosen

end Spec.TypeScript.Full
