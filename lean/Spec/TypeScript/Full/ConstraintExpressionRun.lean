import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeAssertionEval
import Spec.TypeScript.Full.TypeAheadRun

namespace Spec.TypeScript.Full

open Initial

def constraintOperand (src : Read.Input) (ctx : Context) (pos : Nat) (first : Token)
    (child : Reply Node) : Reply Node :=
  match child with
  | .fail .miss => .fail (.syntaxError (if first.kind == .eof then pos else first.span.start))
  | .fail why => .fail why
  | .hit n stop tr =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | .error e => .fail (.lexical e)
    | .ok next =>
      if next.kind = .power ∧ allowsPower ctx.mode first.kind = false
      then .fail (.syntaxError first.span.start)
      else .hit n stop tr

def expressionBoundFinish (src : Read.Input) (ctx : Context) (pos : Nat) (keyword first : Token)
    (child : Reply Node) : Reply (Option (Sum Node Node)) :=
  match constraintOperand src ctx keyword.span.stop first child with
  | .fail why => .fail why
  | .hit n stop tr => .hit (some (.inr n)) stop
      ⟨keyword :: tr.tokens, ⟨.type_parameter, "expression", pos, stop⟩ :: tr.marks⟩

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {first keyword : Token}

theorem constraintOperand_committed (child : Reply Node) :
    constraintOperand src ctx pos first child ≠ .fail .miss := by
  cases child with
  | fail why => cases why <;> simp [constraintOperand]
  | hit n stop tr =>
    rw [constraintOperand]
    split
    · simp
    split <;> simp

theorem eval_constraintExpression (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first) :
    Doc.eval src.entry src.bytes call ctx pos constraintExpression =
      constraintOperand src ctx pos first (call .unary_expression ctx pos) := by
  rw [constraintExpression, Doc.eval, Doc.eval, Doc.eval, Doc.eval, hs]
  dsimp only
  rw [Doc.eval, Doc.eval_choice, Doc.eval_ref, missingExpression_result, hs]
  cases call .unary_expression ctx pos with
  | fail why => cases why <;> rfl
  | hit n stop tr =>
    dsimp only [choiceReply, constraintOperand]
    rw [Doc.eval]
    cases hs' : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | error => rfl
    | ok next =>
      by_cases hp : next.kind = .power <;> cases ha : allowsPower ctx.mode first.kind <;>
        simp [powerIssue, hp, ha, Derivation.append]

theorem eval_expressionBound
    (hk : Doc.eval src.entry src.bytes call ctx pos (typeKeyword (r := .type_parameter) .kwExtends) =
      .hit keyword keyword.span.stop {tokens := [keyword]})
    (route : constraintRoute src ctx keyword.span.stop = .ok (some first)) :
    Doc.eval src.entry src.bytes call ctx pos (opt typeBound) =
      expressionBoundFinish src ctx pos keyword first (call .unary_expression ctx keyword.span.stop) := by
  obtain ⟨hs, ht, he⟩ := constraintRoute_some route
  rw [Doc.eval_opt, typeBound, Doc.eval_choice, Doc.eval, expressionConstraint, Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval, Doc.eval, hk]
  dsimp only
  rw [Doc.eval, Doc.eval_negative, typeAhead_result hs, ht]
  simp only [negativeReply, Bool.false_eq_true, ↓reduceIte]
  rw [Doc.eval, expressionStart_result hs, he]
  simp only [↓reduceIte]
  rw [Doc.eval_cut, eval_constraintExpression (src := src) hs, expressionBoundFinish]
  have committed := constraintOperand_committed (src := src) (ctx := ctx)
    (pos := keyword.span.stop) (first := first) (call .unary_expression ctx keyword.span.stop)
  cases hv : constraintOperand src ctx keyword.span.stop first
      (call .unary_expression ctx keyword.span.stop) with
  | fail why =>
    rw [hv] at committed
    cases why <;> first | contradiction | rfl
  | hit => rfl

end Spec.TypeScript.Full
