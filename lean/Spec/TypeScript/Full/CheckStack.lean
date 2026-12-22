import Spec.TypeScript.Full.Checked
import Spec.TypeScript.Full.CheckStream
import Spec.TypeScript.Full.CheckTraversal

namespace Spec.TypeScript.Full

namespace Visit

def reduce (step : Best → Visit → Best) (best : Best) (work : List Visit) : Best :=
  match work with
  | [] => best
  | v :: rest => reduce step (step best v) (v.pushChildren rest)
termination_by pending work
decreasing_by exact pending_lt v rest

theorem reduce_eq (step : Best → Visit → Best) (best : Best) (work : List Visit) :
    reduce step best work = (walk work).foldl step best := by
  cases work with
  | nil => rw [reduce, walk, List.foldl_nil]
  | cons v rest =>
    rw [reduce, walk, List.foldl_cons, reduce_eq step (step best v) (v.pushChildren rest)]
termination_by pending work
decreasing_by exact pending_lt v rest

end Visit

def stackChecks (checks : List SyntaxCheck) (env : CheckEnv) (root : Node) : Best :=
  Visit.reduce (visitBest checks.zipIdx env) none [⟨root, []⟩]

theorem stackChecks_correct (checks : List SyntaxCheck) (env : CheckEnv) (root : Node) :
    stackChecks checks env root = firstIssue (candidates checks env root) := by
  rw [stackChecks, Visit.reduce_eq, Visit.walk_singleton]
  exact streamChecks_correct checks env root

variable {src : Source} {kind : FileKind}

def SourceFile.stackCheck (file : SourceFile src kind) : Best :=
  stackChecks syntaxChecks file.env file.tree

theorem SourceFile.stackCheck_eq (file : SourceFile src kind) :
    file.stackCheck = file.check :=
  stackChecks_correct syntaxChecks file.env file.tree

def parseCheckedStack (src : Source) (kind : FileKind) : Except CheckedError (SourceFile src kind) :=
  match parseFile src kind with
  | .error reason => .error (.inl reason)
  | .ok file =>
    match file.stackCheck with
    | none => .ok file
    | some issue => .error (.inr issue)

theorem parseCheckedStack_eq (src : Source) (kind : FileKind) :
    parseCheckedStack src kind = parseChecked src kind := by
  cases hp : parseFile src kind with
  | error => simp [parseCheckedStack, parseChecked, hp]
  | ok file =>
    cases hc : file.check <;>
      simp [parseCheckedStack, parseChecked, hp, SourceFile.stackCheck_eq, hc]

end Spec.TypeScript.Full
