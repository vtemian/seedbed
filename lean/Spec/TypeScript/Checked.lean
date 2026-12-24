import Spec.TypeScript.Checks
import Spec.TypeScript.Fuel

namespace Spec.TypeScript.Initial

inductive CheckedReply where
  | hit (tree : Node) (next : Nat) (trace : Derivation)
  | fail (reason : Failure)
  | violation (error : Violation)

def finishChecked (src : Source) : Reply Node → CheckedReply
  | .fail reason => .fail reason
  | .hit tree next trace =>
    match check src tree with
    | none => .hit tree next trace
    | some error => .violation error

def parseChecked (src : Source) (mode : Mode) : CheckedReply :=
  finishChecked src (parseFile src mode)

variable {src : Source} {mode : Mode} {tree : Node} {next : Nat} {trace : Derivation}

theorem checked_hit :
    parseChecked src mode = .hit tree next trace ↔
      parseFile src mode = .hit tree next trace ∧ check src tree = none := by
  unfold parseChecked
  cases parseFile src mode with
  | fail => simp [finishChecked]
  | hit v q tr =>
    cases h : check src v <;> simp [finishChecked, h] <;> grind

theorem checked_fail {reason : Failure} :
    parseChecked src mode = .fail reason ↔ parseFile src mode = .fail reason := by
  unfold parseChecked
  cases parseFile src mode with
  | fail => simp [finishChecked]
  | hit v q tr => cases h : check src v <;> simp [finishChecked, h]

theorem checked_violation {error : Violation} :
    parseChecked src mode = .violation error ↔
      ∃ v q tr, parseFile src mode = .hit v q tr ∧ check src v = some error := by
  unfold parseChecked
  cases parseFile src mode with
  | fail => simp [finishChecked]
  | hit v q tr => cases h : check src v <;> simp [finishChecked, h]

theorem parseChecked_rebuild (h : parseChecked src mode = .hit tree next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  parseFile_rebuild (checked_hit.mp h).1

end Spec.TypeScript.Initial
