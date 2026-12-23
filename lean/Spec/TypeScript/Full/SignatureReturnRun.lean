import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.SignatureReturnEval

namespace Spec.TypeScript.Full

open Initial

def signatureReturnReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow ∨ t.kind = .colon then
      markReply .signature_return (if t.kind = .arrow then "arrow" else "colon") pos
        (prependReply { tokens := [t] } (cutReply t.span.stop (read t.span.stop)))
    else .fail .miss

def returnAfterReply (src : Source) (ctx : Context) (pos : Nat)
    (delimiter : TokenKind) (child : Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = delimiter then child else .fail .miss

variable {src : Source} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

theorem eval_signatureReturnReply :
    eval src call ctx pos signatureReturn =
      signatureReturnReply src ctx pos (call .type_or_predicate (ctx.enter .signatureReturn)) := by
  rw [signatureReturn_result, signatureReturnReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    split
    · cases call .type_or_predicate (ctx.enter .signatureReturn) t.span.stop with
      | hit => rfl
      | fail why => cases why <;> rfl
    · rfl

theorem eval_returnAfterReply {r : Rule} (delimiter : TokenKind) :
    eval src call ctx pos (returnAfter (r := r) delimiter) =
      returnAfterReply src ctx pos delimiter (call .signature_return ctx pos) :=
  returnAfter_result

theorem run_incremental_signature_return (d : Nat) (on : extra .signature_return = true) :
    run (incremental extra) src (d + 1) .signature_return ctx pos =
      signatureReturnReply src ctx pos
        (run (incremental extra) src d .type_or_predicate (ctx.enter .signatureReturn)) := by
  rw [run, incremental_step (body := signatureReturn) on rfl]
  exact eval_signatureReturnReply (call := run (incremental extra) src d)

theorem run_incremental_return_annotation (d : Nat) (on : extra .return_annotation = true) :
    run (incremental extra) src (d + 1) .return_annotation ctx pos =
      markReply .return_annotation "colon" pos (returnAfterReply src ctx pos .colon
        (run (incremental extra) src d .signature_return ctx pos)) := by
  rw [run, incremental_step (body := returnAnnotation) on rfl]
  change eval src (run (incremental extra) src d) ctx pos returnAnnotation = _
  rw [returnAnnotation, eval_tag, ite_eq_left (by rfl), eval_returnAfterReply]

end Spec.TypeScript.Full
