import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.PostfixTypeStep

namespace Spec.TypeScript.Full

open Initial

def postfixRest (src : Read.Input) (ctx : Context) (call : Call Value)
    (head : Node) (pos : Nat) : Nat → Reply Node
  | 0 => .fail .noProgress
  | fuel + 1 =>
    match postfixStep src ctx call pos with
    | .fail .miss => .hit head pos {}
    | .fail why => .fail why
    | .hit suffix q first =>
      if q ≤ pos then .fail .noProgress
      else prependReply first (postfixRest src ctx call (suffix.build ctx head) q fuel)

def postfixReply (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply Node :=
  bindReply (markReply .postfix_type "primary" pos (call .primary_type ctx pos))
    (fun head q => postfixRest src ctx call head q (src.bytes.length - q + 1))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {head : Node} {tr : Derivation} {extra : Rule → Bool}

theorem postfixReply_hit (hit : call .primary_type ctx pos = .hit head stop tr) :
    postfixReply src ctx call pos =
      prependReply { tr with marks := ⟨.postfix_type, "primary", pos, stop⟩ :: tr.marks }
        (postfixRest src ctx call head stop (src.bytes.length - stop + 1)) := by
  simp only [postfixReply, hit, markReply, bindReply]
  cases postfixRest src ctx call head stop (src.bytes.length - stop + 1) <;> rfl

private def postfixFold (ctx : Context) (head : Node) : Reply (List TypeSuffix) → Reply Node
  | .fail why => .fail why
  | .hit xs p rest => .hit (xs.foldl (TypeSuffix.build ctx) head) p rest

private theorem postfix_gather :
    postfixFold ctx head (gather (postfixStep src ctx call) pos fuel) =
      postfixRest src ctx call head pos fuel := by
  induction fuel generalizing pos head with
  | zero => rfl
  | succ fuel ih =>
    rw [gather, postfixRest]
    cases postfixStep src ctx call pos with
    | fail why => cases why <;> rfl
    | hit x p first =>
      by_cases le : p ≤ pos
      · simp only [ite_eq_left le, postfixFold]
      · simp only [ite_eq_right le]
        rw [← ih]
        cases gather (postfixStep src ctx call) p fuel <;> rfl

theorem eval_postfixType : Doc.eval src.entry src.bytes call ctx pos postfixType = postfixReply src ctx call pos := by
  rw [postfixType, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, postfixReply]
  cases markReply .postfix_type "primary" pos (call .primary_type ctx pos) with
  | fail => rfl
  | hit base p first =>
    dsimp only [bindReply]
    rw [Doc.eval_many]
    simp only [eval_postfixStep (src := src)]
    rw [← postfix_gather]
    cases gather (postfixStep src ctx call) p (src.bytes.length - p + 1) <;> rfl

theorem run_incremental_postfix_type (d : Nat) (on : extra .postfix_type = true) :
    Read.run (incremental extra) src (d + 1) .postfix_type ctx pos =
      postfixReply src ctx (Read.run (incremental extra) src d) pos := by
  rw [Read.incremental_step (body := postfixType) on rfl (by decide), Read.eval]
  exact eval_postfixType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
