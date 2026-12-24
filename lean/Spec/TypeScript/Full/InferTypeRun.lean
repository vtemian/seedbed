import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.InferNameRun
import Spec.TypeScript.Full.InferConstraintRun

namespace Spec.TypeScript.Full

open Initial

def inferFinish (ctx : Context) (pos : Nat) (keyword : Token) (ident : Node) (q : Nat)
    (first : Derivation) (bound : Reply (Option Node)) : Reply Node :=
  match bound with
  | .fail why => .fail why
  | .hit value stop last =>
    .hit (Node.infer ctx keyword.span.start ident value stop) stop
      ⟨keyword :: (first.tokens ++ last.tokens),
        ⟨.infer_type, "parameter", pos, q⟩ :: (first.marks ++ last.marks)⟩

def inferAfterName (src : Read.Input) (ctx : Context) (pos : Nat) (keyword : Token)
    (call : Call Value) (child : Reply Node) : Reply Node :=
  match child with
  | .fail why => .fail why
  | .hit ident q first =>
    inferFinish ctx pos keyword ident q first (inferConstraintReply src ctx q call)

def inferTypeReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok keyword =>
    if keyword.kind = .kwInfer then
      if !ctx.flags.typeProbe && (keyword.flags.fixed || keyword.flags.braced) then
        .fail (.syntaxError keyword.span.start)
      else inferAfterName src ctx pos keyword call (inferNameReply src ctx keyword.span.stop d)
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_infer_type (d : Nat) (on : extra .infer_type = true) :
    Read.run (incremental extra) src (d + 1) .infer_type ctx pos =
      inferTypeReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := inferType) on rfl (by decide), Read.eval]
  let call := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes call ctx pos inferType = _
  rw [inferType, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval,
    Read.eval_typeKeyword (src := src) .kwInfer (by decide), inferTypeReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwInfer
    case neg => simp only [ite_eq_right hk]; rfl
    simp only [ite_eq_left hk]
    by_cases escaped : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp only [ite_eq_left escaped]; rfl
    simp only [ite_eq_right escaped, call, eval_inferName_cut (src := src), inferAfterName]
    cases inferNameReply src ctx kw.span.stop d with
    | fail => rfl
    | hit ident q first =>
      simp only [markReply, Doc.eval_seq, eval_inferConstraint (src := src), Doc.eval_here, inferFinish]
      cases inferConstraintReply src ctx q (Read.run (incremental extra) src d) with
      | fail => rfl
      | hit => simp [bindReply, Derivation.append]

end Spec.TypeScript.Full
