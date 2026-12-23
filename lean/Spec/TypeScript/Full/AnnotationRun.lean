import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def Node.missingType (ctx : Context) (pos : Nat) : Node :=
  Node.reference ctx (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) none pos

def typeOperandReply (src : Source) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match scan src pos .typeDelimiter ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if typeOperandBoundary t.kind then .hit (Node.missingType ctx pos) pos {} else child
  else child

def annotationFinish (pos : Nat) (colon : Token) (child : Reply Node) : Reply Node :=
  markReply .annotation "colon" pos
    (prependReply { tokens := [colon] } (cutReply colon.span.stop child))

def annotationReply (src : Source) (ctx : Context) (pos : Nat) (ty : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .colon then
      annotationFinish pos t (typeOperandReply src ctx t.span.stop (ty t.span.stop))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_annotationTarget :
    eval src call ctx pos annotationTarget = typeOperandReply src ctx pos (call .type ctx pos) := by
  unfold typeOperandReply
  cases probe : ctx.flags.typeProbe with
  | false => exact annotationTarget_strict probe
  | true => exact annotationTarget_probe probe

theorem eval_annotation :
    eval src call ctx pos annotation = annotationReply src ctx pos (call .type ctx) := by
  rw [annotation, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval, annotationReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .colon
    · have htok : t.kind = .colon ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk]
      rw [eval_cut, eval_annotationTarget, annotationFinish]
      cases cutReply t.span.stop (typeOperandReply src ctx t.span.stop (call .type ctx t.span.stop)) <;> rfl
    · simp [hk, markReply]

theorem run_incremental_annotation (d : Nat) (on : extra .annotation = true) :
    run (incremental extra) src (d + 1) .annotation ctx pos =
      annotationReply src ctx pos (run (incremental extra) src d .type ctx) := by
  rw [run, incremental_step (body := annotation) on rfl]
  exact eval_annotation (call := run (incremental extra) src d)

end Spec.TypeScript.Full
