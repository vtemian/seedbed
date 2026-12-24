import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.NamedTupleEval

namespace Spec.TypeScript.Full

open Initial

def optionalReply (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Node → Reply Node
  | .fail why => .fail why
  | .hit value stop tr =>
    let first := ⟨.optional_type, "type", pos, stop⟩ :: tr.marks
    match value.tupleOptional with
    | none => .hit value stop ⟨tr.tokens, first⟩
    | some result =>
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
      | .error e => .fail (.lexical e)
      | .ok _ => .hit result stop ⟨tr.tokens, first ++ [⟨.optional_type, "question", stop, stop⟩]⟩

def tupleOperandReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  if ctx.flags.typeProbe then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind == .rightBracket || t.kind == .comma then
        .hit (Node.missingType ctx pos) pos {}
      else child
  else child

inductive TuplePrefix where
  | rest (start : Nat)
  | named (dots : Option Node) (name : Node) (question : Option Node)

def TuplePrefix.build (ctx : Context) (pre : TuplePrefix) (child : Node) : Node :=
  match pre with
  | .rest start => .inContext ctx ⟨start, child.span.stop⟩ .restType (.child child .nil)
  | .named dots name question => Node.namedMember ctx dots name question child

def TuplePrefix.apply (ctx : Context) (pre : TuplePrefix) (pos : Nat)
    (first : Nat → Derivation) (answer : Reply Node) : Reply Node :=
  match cutReply pos answer with
  | .fail why => .fail why
  | .hit n stop tr => .hit (pre.build ctx n) stop
      ⟨(first stop).tokens ++ tr.tokens, (first stop).marks ++ tr.marks⟩

def restPrefix (pos : Nat) (dots : Token) (stop : Nat) : Derivation :=
  ⟨[dots], [⟨.rest_type, "dots", pos, stop⟩]⟩

def restReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .ellipsis then
      (TuplePrefix.rest t.span.start).apply ctx t.span.stop (restPrefix pos t)
        (tupleOperandReply src ctx t.span.stop (child t.span.stop))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_optional_type (d : Nat) (on : extra .optional_type = true) :
    Read.run (incremental extra) src (d + 1) .optional_type ctx pos =
      optionalReply src ctx pos (Read.run (incremental extra) src d .type ctx pos) := by
  rw [Read.incremental_step (body := optionalType) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos optionalType = optionalReply src ctx pos (read .type ctx pos)
  rw [optionalType, Doc.eval, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases read .type ctx pos with
  | fail => rfl
  | hit v q tr =>
    have active : enabled .optional_type ⟨"question", by decide⟩ ctx = true := rfl
    cases hv : v.tupleOptional with
    | none => simp [optionalReply, markReply, hv]
    | some result =>
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal <;>
        simp [optionalReply, markReply, hv, Doc.eval, hs, active, Derivation.append]

theorem eval_tupleOperand {r : Rule} (actual : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (tupleOperand actual) =
      tupleOperandReply src ctx pos (Doc.eval src.entry src.bytes call ctx pos actual) := by
  cases hp : ctx.flags.typeProbe with
  | false => rw [tupleOperand_strict hp, tupleOperandReply]; simp [hp]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [tupleOperand, missingTypeAt, tupleOperandReply, hp, Doc.eval, hs]
    | ok t =>
      cases hb : (t.kind == .rightBracket || t.kind == .comma) <;>
        simp [tupleOperand, missingTypeAt, Node.missingType, tupleOperandReply, hp, Doc.eval,
          hs, hb, Derivation.append]

theorem run_incremental_rest_type (d : Nat) (on : extra .rest_type = true) :
    Read.run (incremental extra) src (d + 1) .rest_type ctx pos =
      restReply src ctx pos (Read.run (incremental extra) src d .type ctx) := by
  rw [Read.incremental_step (body := restType) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos restType = restReply src ctx pos (read .type ctx)
  rw [restType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, restReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .ellipsis
    case neg => simp [hk, markReply]
    have ne : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left hk, ite_eq_left (And.intro hk ne), Doc.eval_cut, eval_tupleOperand (src := src),
      Doc.eval_ref, TuplePrefix.apply]
    cases cutReply t.span.stop
      (tupleOperandReply src ctx t.span.stop (read .type ctx t.span.stop)) <;> rfl

end Spec.TypeScript.Full
