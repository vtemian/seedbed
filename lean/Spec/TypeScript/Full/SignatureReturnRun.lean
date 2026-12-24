import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.SignatureReturnEval

namespace Spec.TypeScript.Full

open Initial

def signatureReturnReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .arrow ∨ t.kind = .colon then
      markReply .signature_return (if t.kind = .arrow then "arrow" else "colon") pos
        (prependReply { tokens := [t] } (cutReply t.span.stop (read t.span.stop)))
    else .fail .miss

def returnAfterReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (delimiter : TokenKind) (child : Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = delimiter then child else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

theorem eval_signatureReturnReply :
    Doc.eval src.entry src.bytes call ctx pos signatureReturn =
      signatureReturnReply src ctx pos (call .type_or_predicate (ctx.enter .signatureReturn)) := by
  rw [signatureReturn_result, signatureReturnReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    split
    · cases call .type_or_predicate (ctx.enter .signatureReturn) t.span.stop with
      | hit => rfl
      | fail why => cases why <;> rfl
    · rfl

theorem eval_returnAfterReply {r : Rule} (delimiter : TokenKind) :
    Doc.eval src.entry src.bytes call ctx pos (returnAfter (r := r) delimiter) =
      returnAfterReply src ctx pos delimiter (call .signature_return ctx pos) :=
  returnAfter_result

theorem run_incremental_signature_return (d : Nat) (on : extra .signature_return = true) :
    Read.run (incremental extra) src (d + 1) .signature_return ctx pos =
      signatureReturnReply src ctx pos
        (Read.run (incremental extra) src d .type_or_predicate (ctx.enter .signatureReturn)) := by
  rw [Read.incremental_step (body := signatureReturn) on rfl (by decide), Read.eval]
  exact eval_signatureReturnReply (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_return_annotation (d : Nat) (on : extra .return_annotation = true) :
    Read.run (incremental extra) src (d + 1) .return_annotation ctx pos =
      markReply .return_annotation "colon" pos (returnAfterReply src ctx pos .colon
        (Read.run (incremental extra) src d .signature_return ctx pos)) := by
  rw [Read.incremental_step (body := returnAnnotation) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos returnAnnotation = _
  rw [returnAnnotation, Doc.eval_tag, ite_eq_left (by rfl), eval_returnAfterReply (src := src)]

end Spec.TypeScript.Full
