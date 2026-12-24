import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def Node.missingType (ctx : Context) (pos : Nat) : Node :=
  Node.reference ctx (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) none pos

def typeOperandReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | .error e => .fail (.lexical e)
    | .ok t => if typeOperandBoundary t.kind then .hit (Node.missingType ctx pos) pos {} else child
  else child

def annotationFinish (pos : Nat) (colon : Token) (child : Reply Node) : Reply Node :=
  markReply .annotation "colon" pos
    (prependReply { tokens := [colon] } (cutReply colon.span.stop child))

def annotationReply (src : Read.Input) (ctx : Context) (pos : Nat) (ty : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .colon then
      annotationFinish pos t (typeOperandReply src ctx t.span.stop (ty t.span.stop))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_annotationTarget :
    Doc.eval src.entry src.bytes call ctx pos annotationTarget = typeOperandReply src ctx pos (call .type ctx pos) := by
  unfold typeOperandReply
  cases probe : ctx.flags.typeProbe with
  | false => exact annotationTarget_strict probe
  | true => exact annotationTarget_probe probe

theorem eval_annotation :
    Doc.eval src.entry src.bytes call ctx pos annotation = annotationReply src ctx pos (call .type ctx) := by
  rw [annotation, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, tok, Doc.eval, annotationReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .colon
    · have htok : t.kind = .colon ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk]
      rw [Doc.eval_cut, eval_annotationTarget (src := src), annotationFinish]
      cases cutReply t.span.stop (typeOperandReply src ctx t.span.stop (call .type ctx t.span.stop)) <;> rfl
    · simp [hk, markReply]

theorem run_incremental_annotation (d : Nat) (on : extra .annotation = true) :
    Read.run (incremental extra) src (d + 1) .annotation ctx pos =
      annotationReply src ctx pos (Read.run (incremental extra) src d .type ctx) := by
  rw [Read.incremental_step (body := annotation) on rfl (by decide), Read.eval]
  exact eval_annotation (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
