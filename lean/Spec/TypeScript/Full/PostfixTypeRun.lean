import Spec.TypeScript.Full.PostfixTypeStep

namespace Spec.TypeScript.Full

open Initial

def postfixRest (src : Source) (ctx : Context) (call : Call Value)
    (head : Node) (pos : Nat) : Nat → Reply Node
  | 0 => .fail .noProgress
  | fuel + 1 =>
    match postfixStep src ctx call pos with
    | .fail .miss => .hit head pos {}
    | .fail why => .fail why
    | .hit suffix q first =>
      if q ≤ pos then .fail .noProgress
      else prependReply first (postfixRest src ctx call (suffix.build ctx head) q fuel)

def postfixReply (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply Node :=
  bindReply (markReply .postfix_type "primary" pos (call .primary_type ctx pos))
    (fun head q => postfixRest src ctx call head q (src.length - q + 1))

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop fuel : Nat}
  {head : Node} {tr : Derivation} {extra : Rule → Bool}

theorem postfixReply_hit (hit : call .primary_type ctx pos = .hit head stop tr) :
    postfixReply src ctx call pos =
      prependReply { tr with marks := ⟨.postfix_type, "primary", pos, stop⟩ :: tr.marks }
        (postfixRest src ctx call head stop (src.length - stop + 1)) := by
  simp only [postfixReply, hit, markReply, bindReply]
  cases postfixRest src ctx call head stop (src.length - stop + 1) <;> rfl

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

theorem eval_postfixType : eval src call ctx pos postfixType = postfixReply src ctx call pos := by
  rw [postfixType, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl), eval_ref, postfixReply]
  cases markReply .postfix_type "primary" pos (call .primary_type ctx pos) with
  | fail => rfl
  | hit base p first =>
    dsimp only [bindReply]
    rw [eval_many]
    simp only [eval_postfixStep]
    rw [← postfix_gather]
    cases gather (postfixStep src ctx call) p (src.length - p + 1) <;> rfl

theorem run_incremental_postfix_type (d : Nat) (on : extra .postfix_type = true) :
    run (incremental extra) src (d + 1) .postfix_type ctx pos =
      postfixReply src ctx (run (incremental extra) src d) pos := by
  rw [run, incremental_step (body := postfixType) on rfl]
  exact eval_postfixType (call := run (incremental extra) src d)

end Spec.TypeScript.Full
