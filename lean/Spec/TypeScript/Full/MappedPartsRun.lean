import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.MappedPartsEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def remapReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwAs then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else markReply .remap "as" pos (prependReply {tokens := [t]}
        (cutReply t.span.stop (child t.span.stop)))
    else .fail .miss

def mappedParameterFinish (ctx : Context) (pos : Nat) (name : Node) (anchor : Nat)
    (first : Derivation) (kw : Token) (child : Reply Node) : Reply Node :=
  match cutReply anchor child with
  | .fail why => .fail why
  | .hit ty stop last =>
    .hit (Node.typeParam ctx none name (some (.inl ty)) none stop) stop
      ⟨first.tokens ++ (kw :: last.tokens),
        ⟨.mapped_type_parameter, "in", pos, stop⟩ :: (first.marks ++ last.marks)⟩

def mappedParameterReply (src : Read.Input) (ctx : Context) (pos : Nat) (child : Nat → Reply Node)
    (ident : Reply Node) : Reply Node :=
  match ident with
  | .fail why => .fail why
  | .hit name anchor first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes anchor .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .kwIn then
        if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else mappedParameterFinish ctx pos name anchor first t (child t.span.stop)
      else .fail (.syntaxError t.span.start)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_remap :
    Doc.eval src.entry src.bytes call ctx pos remap = remapReply src ctx pos (call .type ctx) := by
  rw [remap, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, Read.eval_typeKeyword (src := src) .kwAs (by decide),
    remapReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwAs
    · simp only [ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval_cut, Doc.eval_ref]
        cases cutReply t.span.stop (call .type ctx t.span.stop) <;> rfl
    · simp only [ite_eq_right hk, markReply]

theorem eval_mappedTypeParameter :
    Doc.eval src.entry src.bytes call ctx pos mappedTypeParameter =
      mappedParameterReply src ctx pos (call .type ctx) (call .property_identifier ctx pos) := by
  rw [mappedTypeParameter, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, Doc.eval_ref,
    mappedParameterReply.eq_def]
  cases call .property_identifier ctx pos with
  | fail => rfl
  | hit name anchor first =>
    dsimp only
    rw [Doc.eval_cut, Doc.eval, expectedTypeKeyword, Doc.eval, Doc.eval, signatureDelimiter, Doc.eval, Doc.eval]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes anchor .normal with
    | error => rfl
    | ok t =>
      by_cases hk : t.kind = .kwIn
      case neg => simp [hk, markReply, cutReply]
      simp only [hk, beq_self_eq_true, ↓reduceIte]
      simp only [Read.eval_typeKeyword (src := src) .kwIn (by decide), hs, ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval, mappedParameterFinish]
        cases call .type ctx t.span.stop with
        | fail why => cases why <;> rfl
        | hit => simp [markReply, cutReply, Derivation.append]

theorem run_incremental_remap (d : Nat) (on : extra .remap = true) :
    Read.run (incremental extra) src (d + 1) .remap ctx pos =
      remapReply src ctx pos (Read.run (incremental extra) src d .type ctx) := by
  rw [Read.incremental_step (body := remap) on rfl (by decide), Read.eval]
  exact eval_remap (src := src) (call := Read.run (incremental extra) src d)

theorem run_incremental_mapped_type_parameter (d : Nat) (on : extra .mapped_type_parameter = true) :
    Read.run (incremental extra) src (d + 1) .mapped_type_parameter ctx pos =
      mappedParameterReply src ctx pos (Read.run (incremental extra) src d .type ctx)
        (Read.run grammar src d .property_identifier ctx pos) := by
  rw [Read.incremental_step (body := mappedTypeParameter) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos mappedTypeParameter = _
  have leaf : Read.run (incremental extra) src d .property_identifier ctx pos =
      Read.run grammar src d .property_identifier ctx pos :=
    congrFun (congrFun (Read.incremental_available (extra := extra) (src := src)
      (depth := d) (r := .property_identifier) rfl) ctx) pos
  rw [eval_mappedTypeParameter (src := src), leaf]

end Spec.TypeScript.Full
