import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.ImportTokenRun

namespace Spec.TypeScript.Full

open Initial

def moduleScope (ctx : Context) (exported : Bool) : Context :=
  if exported then ctx.enter .exportBody else ctx

def moduleFinish (src : Source) (ctx : Context) (pos d : Nat) (build : Nat → Node) : Reply Node :=
  bindReply (checkedStopReply src ctx pos d) fun stop p => .hit (build stop) p {}

theorem moduleFinish_committed {src : Source} {ctx : Context} {pos d : Nat} {build : Nat → Node} :
    moduleFinish src ctx pos d build ≠ .fail .miss := by
  rw [moduleFinish]
  cases h : checkedStopReply src ctx pos d with
  | fail why => cases why <;> first | exact False.elim (checkedStopReply_committed h) | simp [bindReply]
  | hit => simp [bindReply]

theorem moduleFinish_settled {src : Source} {ctx : Context} {pos d : Nat} {build : Nat → Node}
    (target : Rule) (valid : checkedStopReply src ctx pos d ≠ .fail (.pending target)) :
    moduleFinish src ctx pos d build ≠ .fail (.pending target) := by
  rw [moduleFinish]
  cases h : checkedStopReply src ctx pos d with
  | fail why =>
    simp only [bindReply]
    intro bad
    exact valid (h.trans (by cases bad; rfl))
  | hit => simp [bindReply]

end Spec.TypeScript.Full
