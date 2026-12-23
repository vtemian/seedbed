import Spec.TypeScript.Full.MappedPartsEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def remapReply (src : Source) (ctx : Context) (pos : Nat) (child : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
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

def mappedParameterReply (src : Source) (ctx : Context) (pos : Nat) (child : Nat → Reply Node)
    (ident : Reply Node) : Reply Node :=
  match ident with
  | .fail why => .fail why
  | .hit name anchor first =>
    match scan src anchor .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .kwIn then
        if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else mappedParameterFinish ctx pos name anchor first t (child t.span.stop)
      else .fail (.syntaxError t.span.start)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_remap :
    eval src call ctx pos remap = remapReply src ctx pos (call .type ctx) := by
  rw [remap, eval_tag, ite_eq_left (by rfl), eval, eval, eval_typeKeyword .kwAs (by decide),
    remapReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwAs
    · simp only [ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eval_cut, eval_ref]
        cases cutReply t.span.stop (call .type ctx t.span.stop) <;> rfl
    · simp only [ite_eq_right hk, markReply]

theorem eval_mappedTypeParameter :
    eval src call ctx pos mappedTypeParameter =
      mappedParameterReply src ctx pos (call .type ctx) (call .property_identifier ctx pos) := by
  rw [mappedTypeParameter, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, eval_ref,
    mappedParameterReply.eq_def]
  cases call .property_identifier ctx pos with
  | fail => rfl
  | hit name anchor first =>
    dsimp only
    rw [eval_cut, eval, expectedTypeKeyword, eval, eval, signatureDelimiter, eval, eval]
    cases hs : scan src anchor .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases hk : t.kind = .kwIn
      case neg => simp [hk, markReply, cutReply]
      simp only [hk, beq_self_eq_true, ↓reduceIte]
      simp only [eval_typeKeyword .kwIn (by decide), hs, ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eval, mappedParameterFinish]
        cases call .type ctx t.span.stop with
        | fail why => cases why <;> rfl
        | hit => simp [markReply, cutReply, Derivation.append]

theorem run_incremental_remap (d : Nat) (on : extra .remap = true) :
    run (incremental extra) src (d + 1) .remap ctx pos =
      remapReply src ctx pos (run (incremental extra) src d .type ctx) := by
  rw [run, incremental_step (body := remap) on rfl]
  exact eval_remap (call := run (incremental extra) src d)

theorem run_incremental_mapped_type_parameter (d : Nat) (on : extra .mapped_type_parameter = true) :
    run (incremental extra) src (d + 1) .mapped_type_parameter ctx pos =
      mappedParameterReply src ctx pos (run (incremental extra) src d .type ctx)
        (run grammar src d .property_identifier ctx pos) := by
  rw [run, incremental_step (body := mappedTypeParameter) on rfl]
  change eval src (run (incremental extra) src d) ctx pos mappedTypeParameter = _
  have leaf : run (incremental extra) src d .property_identifier ctx pos =
      run grammar src d .property_identifier ctx pos :=
    congrFun (congrFun (incremental_available (extra := extra) (src := src) (entry := none)
      (depth := d) (r := .property_identifier) rfl) ctx) pos
  rw [eval_mappedTypeParameter, leaf]

end Spec.TypeScript.Full
