import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.ConstituentRun
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Full.TypePrefixOp

namespace Spec.TypeScript.Full

open Initial

def typeOperatorFinish (ctx : Context) (pos : Nat) (op : TypePrefixOp) (t : Token)
    (child : Reply Node) : Reply Node :=
  match cutReply t.span.stop child with
  | .fail why => .fail why
  | .hit value stop tr =>
    .hit (op.node ⟨t.span.start, value.span.stop⟩ (Flags.ofContext ctx) value) stop
      ⟨t :: tr.tokens, ⟨.type_operator, op.label.val, pos, stop⟩ :: tr.marks⟩

def typePrefixReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (op : TypePrefixOp) (t : Token) : Reply Node :=
  if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
    .fail (.syntaxError t.span.start)
  else typeOperatorFinish ctx pos op t (constituentReply src ctx t.span.stop .intersection
    (call .type_operator ctx t.span.stop))

def typeOperatorBase (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  choiceReply (markReply .type_operator "infer" pos (call .infer_type ctx pos))
    (markReply .type_operator "postfix" pos (call .postfix_type (ctx.enter .conditionalArm) pos))

def typeOperatorReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match typePrefixOp t.kind with
    | some op => typePrefixReply src ctx pos call op t
    | none => typeOperatorBase ctx pos call

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {op : TypePrefixOp} {t : Token}

theorem typePrefixReply_committed : typePrefixReply src ctx pos call op t ≠ .fail .miss := by
  rw [typePrefixReply]
  split
  · simp
  rw [typeOperatorFinish]
  cases constituentReply src ctx t.span.stop .intersection (call .type_operator ctx t.span.stop) with
  | fail why => cases why <;> simp [cutReply]
  | hit => simp [cutReply]

private def TypePrefixOp.form (op : TypePrefixOp) : Body .type_operator Node :=
  typePrefix op.label op.token op.valid

private theorem eval_prefixForm (op : TypePrefixOp) :
    eval src call ctx pos op.form =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if t.kind = op.token then typePrefixReply src ctx pos call op t else .fail .miss := by
  have active : enabled .type_operator op.label ctx = true := by cases op <;> rfl
  have ne : op.token ≠ .eof := by cases op <;> decide
  rw [TypePrefixOp.form, typePrefix, eval_tag, ite_eq_left active, eval_mapWithContext, eval,
    eval_typeKeyword op.token ne]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = op.token
    case neg => simp only [ite_eq_right hk, markReply]
    simp only [ite_eq_left hk, typePrefixReply]
    by_cases escaped : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) = true
    · simp only [ite_eq_left escaped, markReply]
    simp only [ite_eq_right escaped]
    rw [eval_cut, eval_constituentReply, eval_ref, typeOperatorFinish]
    cases cutReply t.span.stop (constituentReply src ctx t.span.stop .intersection
      (call .type_operator ctx t.span.stop)) <;> rfl

private def operand : Body .type_operator Node :=
  .choice (.tag ⟨"infer", by decide⟩ (.ref .infer_type))
    (.tag ⟨"postfix", by decide⟩ (.within .conditionalArm (.ref .postfix_type)))

private theorem eval_operand : eval src call ctx pos operand = typeOperatorBase ctx pos call := by
  rw [operand, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval_tag,
    ite_eq_left (by rfl), eval_within, eval_ref]
  rfl

private theorem prefixes : typeOperator =
    .choice TypePrefixOp.keyof.form
      (.choice TypePrefixOp.unique.form (.choice TypePrefixOp.readonly.form operand)) := rfl

private theorem prefixMiss (other : Reply Node) : choiceReply (.fail .miss) other = other := rfl

theorem eval_typeOperator :
    eval src call ctx pos typeOperator = typeOperatorReply src ctx pos call := by
  rw [prefixes, eval_choice, eval_prefixForm, eval_choice, eval_prefixForm, eval_choice,
    eval_prefixForm, eval_operand, typeOperatorReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [TypePrefixOp.token, typePrefixOp]
    by_cases keyof : t.kind = .kwKeyof
    · erw [ite_eq_left keyof, ite_eq_left keyof]
      exact callable_choice typePrefixReply_committed
    erw [ite_eq_right keyof, ite_eq_right keyof]
    simp only [prefixMiss]
    by_cases unique : t.kind = .kwUnique
    · erw [ite_eq_left unique, ite_eq_left unique]
      exact callable_choice typePrefixReply_committed
    erw [ite_eq_right unique, ite_eq_right unique]
    simp only [prefixMiss]
    by_cases readonly : t.kind = .kwReadonly
    · erw [ite_eq_left readonly, ite_eq_left readonly]
      exact callable_choice typePrefixReply_committed
    erw [ite_eq_right readonly, ite_eq_right readonly]
    simp only [prefixMiss]

theorem run_incremental_type_operator (d : Nat) (on : extra .type_operator = true) :
    run (incremental extra) src (d + 1) .type_operator ctx pos =
      typeOperatorReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := typeOperator) on rfl]
  exact eval_typeOperator (call := run (incremental extra) src d)

end Spec.TypeScript.Full
