import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural

namespace Spec.TypeScript.Full

open Initial

def jsdocEqual (src : Read.Input) (ctx : Context) (ty : Node) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok eq =>
    if eq.kind = .equal then
      .hit (Node.jsdocOptional ctx ty (some eq)) eq.span.stop
        ⟨[eq], [⟨.jsdoc_parameter_type, "optional", pos, eq.span.stop⟩]⟩
    else .hit ty pos {}

def jsdocDots (ctx : Context) (pos : Nat) (dots : Token) (child : Reply Node) : Reply Node :=
  match cutReply dots.span.stop child with
  | .fail why => .fail why
  | .hit ty stop tr =>
    .hit (Node.inContext ctx ⟨dots.span.start, ty.span.stop⟩ .jSDocVariadicType (.child ty .nil))
      stop ⟨dots :: tr.tokens, ⟨.jsdoc_parameter_type, "variadic", pos, stop⟩ :: tr.marks⟩

def jsdocCore (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    if first.kind = .ellipsis then
      jsdocDots ctx pos first (call .type_or_predicate ctx first.span.stop)
    else if first.kind = .kwModule then .fail .miss
    else markReply .jsdoc_parameter_type "type" pos (call .type_or_predicate ctx pos)

def jsdocTypedReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  choiceReply (markReply .jsdoc_parameter_type "namepath" pos
    (call .jsdoc_namepath_type (ctx.enter .jsdoc) pos))
    (bindReply (jsdocCore src (ctx.enter .jsdoc) pos call) (jsdocEqual src (ctx.enter .jsdoc)))

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value} {extra : Rule → Bool}

private theorem plain {t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := .jsdoc_parameter_type) src.entry src.bytes call ctx pos
      (.tag ⟨"type", by decide⟩ (.map Prod.snd
        (.seq (.negative (tok .kwModule)) (.ref .type_or_predicate)))) =
      if t.kind = .kwModule then .fail .miss
      else markReply .jsdoc_parameter_type "type" pos (call .type_or_predicate ctx pos) := by
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq, Doc.eval_negative,
    tok, Doc.eval, hs]
  by_cases hk : t.kind = .kwModule
  · simp [hk, negativeReply, bindReply, markReply]
  simp only [hk, false_and, ↓reduceIte, negativeReply, bindReply_pure, Doc.eval_ref]
  cases call .type_or_predicate ctx pos <;> simp [bindReply, markReply, Derivation.append]

private theorem core :
    Doc.eval src.entry src.bytes call ctx pos (.choice jsdocVariadic
      (.tag ⟨"type", by decide⟩ (.map Prod.snd
        (.seq (.negative (tok .kwModule)) (.ref .type_or_predicate))))) =
      jsdocCore src ctx pos call := by
  rw [Doc.eval_choice, jsdocVariadic, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, jsdocCore]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases dots : first.kind = .ellipsis
    · have ne : first.kind ≠ .eof := by rw [dots]; decide
      simp only [ite_eq_left (And.intro dots ne), ite_eq_left dots, Doc.eval_cut, Doc.eval_ref]
      cases call .type_or_predicate ctx first.span.stop with
      | fail why => cases why <;> rfl
      | hit => rfl
    simp only [dots, false_and, ↓reduceIte, choiceReply, markReply]
    exact plain (src := src) hs

theorem eval_jsdocTypedParameter :
    Doc.eval src.entry src.bytes call ctx pos jsdocTypedParameter =
      bindReply (jsdocCore src ctx pos call) (jsdocEqual src ctx) := by
  simp only [jsdocTypedParameter]
  rw [Doc.eval_mapWithContext, Doc.eval, core (src := src)]
  cases jsdocCore src ctx pos call with
  | fail => rfl
  | hit v q tr =>
    have on : enabled .jsdoc_parameter_type ⟨"optional", by decide⟩ ctx = true := rfl
    simp only [Doc.eval_opt, Doc.eval_tag, on, ↓reduceIte, tok, Doc.eval, bindReply, jsdocEqual]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => rfl
    | ok eq =>
      by_cases yes : eq.kind = .equal
      · simp [yes, markReply, optReply]
      · simp [yes, markReply, optReply, Node.jsdocOptional, Derivation.append]

theorem eval_jsdocParameterType :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameterType = jsdocTypedReply src ctx pos call := by
  rw [jsdocTypedReply, jsdocParameterType, Doc.eval_within, Doc.eval_choice, Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval_ref, eval_jsdocTypedParameter (src := src)]

theorem run_incremental_jsdoc_parameter_type (d : Nat)
    (on : extra .jsdoc_parameter_type = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_parameter_type ctx pos =
      src.leave ctx.mode (jsdocTypedReply (src.entered pos) ctx pos
        (Read.run (incremental extra) (src.entered pos) d)) := by
  have body : incremental extra .jsdoc_parameter_type = some jsdocParameterType := by
    simp [incremental, Graph.restrict, on,
      show grammar .jsdoc_parameter_type = some jsdocParameterType by rfl]
  rw [Read.run_doc_step body]
  exact congrArg (src.leave ctx.mode) (eval_jsdocParameterType (src := src.entered pos)
    (ctx := ctx) (pos := pos) (call := Read.run (incremental extra) (src.entered pos) d))

theorem run_entered_jsdoc_parameter_type (d : Nat) (entry : Nat)
    (on : extra .jsdoc_parameter_type = true) :
    Read.run (incremental extra) (src.entered entry) (d + 1) .jsdoc_parameter_type ctx pos =
      jsdocTypedReply (src.entered entry) ctx pos
        (Read.run (incremental extra) (src.entered entry) d) := by
  rw [run_incremental_jsdoc_parameter_type d on, Read.Input.entered_twice, Read.Input.leave_entered]

end Spec.TypeScript.Full
