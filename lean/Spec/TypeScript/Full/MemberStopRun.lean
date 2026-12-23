import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

def memberEnd (ctx : Context) (pos : Nat) (t : Token) : Reply Terminator → Reply Nat
  | .fail .miss => if ctx.flags.typeProbe then .hit pos pos {} else .fail (.syntaxError t.span.start)
  | .fail why => .fail why
  | .hit _ stop tr => .hit stop stop tr

def memberStopReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Nat :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => memberEnd ctx pos t (call .type_member_terminator ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat} {r : Rule}

theorem eval_memberStop :
    eval src call ctx pos (memberStop (r := r)) = memberStopReply src ctx pos call := by
  rw [memberStop, checkedStop, eval, eval, eval, eval, eval, memberStopReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    rw [eval_opt, eval_ref]
    cases call .type_member_terminator ctx pos with
    | fail why => cases why <;> simp only [optReply, memberEnd] <;> cases ctx.flags.typeProbe <;> rfl
    | hit => simp [optReply, memberEnd, eval_here, Derivation.append]

theorem memberStopReply_committed :
    memberStopReply src ctx pos call ≠ .fail .miss := by
  rw [memberStopReply]
  split
  · simp
  cases call .type_member_terminator ctx pos with
  | hit => simp [memberEnd]
  | fail why => cases why <;> simp only [memberEnd] <;> cases ctx.flags.typeProbe <;> simp

theorem cut_memberStopReply :
    cutReply start (memberStopReply src ctx pos call) = memberStopReply src ctx pos call :=
  import_cut_stable _ _ memberStopReply_committed

end Spec.TypeScript.Full
