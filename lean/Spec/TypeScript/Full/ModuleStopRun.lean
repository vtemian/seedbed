import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.StatementStopRun
import Spec.TypeScript.Full.ImportTokenRun

namespace Spec.TypeScript.Full

open Initial

def moduleScope (ctx : Context) (exported : Bool) : Context :=
  if exported then ctx.enter .exportBody else ctx

def moduleFinish (src : Read.Input) (ctx : Context) (pos d : Nat) (build : Nat → Node) : Reply Node :=
  bindReply (Read.checkedStopReply src ctx pos d) fun stop p => .hit (build stop) p {}

theorem moduleFinish_committed {src : Read.Input} {ctx : Context} {pos d : Nat} {build : Nat → Node} :
    moduleFinish src ctx pos d build ≠ .fail .miss := by
  rw [moduleFinish]
  cases h : Read.checkedStopReply src ctx pos d with
  | fail why => cases why <;> first | exact False.elim (Read.checkedStopReply_committed h) | simp [bindReply]
  | hit => simp [bindReply]

theorem moduleFinish_settled {src : Read.Input} {ctx : Context} {pos d : Nat} {build : Nat → Node}
    (target : Rule) (valid : Read.checkedStopReply src ctx pos d ≠ .fail (.pending target)) :
    moduleFinish src ctx pos d build ≠ .fail (.pending target) := by
  rw [moduleFinish]
  cases h : Read.checkedStopReply src ctx pos d with
  | fail why =>
    simp only [bindReply]
    intro bad
    exact valid (h.trans (by cases bad; rfl))
  | hit => simp [bindReply]

end Spec.TypeScript.Full
