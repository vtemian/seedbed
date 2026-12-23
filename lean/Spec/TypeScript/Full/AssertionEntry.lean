import Spec.TypeScript.Full.InitializerRun

namespace Spec.TypeScript.Full

open Initial

def assertionFinish (ctx : Context) (pos : Nat) (left : Token) (ty : Node)
    (first : Derivation) (right : Token) (child : Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit value stop last =>
    .hit (Node.inContext ctx ⟨left.span.start, value.span.stop⟩ .typeAssertionExpression
      (.child ty (.child value .nil))) stop
      ⟨left :: (first.tokens ++ right :: last.tokens),
        ⟨.type_assertion, "angle", pos, stop⟩ :: (first.marks ++ last.marks)⟩

def assertionClose (src : Source) (ctx : Context) (pos : Nat) (left : Token) (ty : Node)
    (next : Nat) (first : Derivation) (read : Nat → Reply Node) : Reply Node :=
  match scan src next .typeDelimiter ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .greater then
      assertionFinish ctx pos left ty first right
        (recoverExpression src ctx right.span.stop (read right.span.stop))
    else .fail (.syntaxError right.span.start)

def assertionAfterType (src : Source) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) (read : Nat → Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit ty next first => assertionClose src ctx pos left ty next first read

def assertionEntry (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if ctx.mode = .tsx then .fail .miss else
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = .less then
        assertionAfterType src ctx pos left (call .type ctx left.span.stop)
          (call .unary_expression ctx)
      else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem assertionFinish_missing (start : Nat) (left : Token) (ty : Node)
    (first : Derivation) (right : Token) :
    assertionFinish ctx start left ty first right (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases scan src pos .normal ctx.mode <;> rfl

private theorem eval_assertionClose :
    eval (owner := .type_assertion) src call ctx pos typeArgumentClose =
      match scan src pos .typeDelimiter ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .greater then .hit t t.span.stop { tokens := [t] }
        else .fail (.syntaxError t.span.start) := by
  cases hs : scan src pos .typeDelimiter ctx.mode with
  | error => simp [typeArgumentClose, eval, hs]
  | ok t =>
    by_cases hk : t.kind = .greater <;>
      simp [typeArgumentClose, eval, hs, hk, Derivation.append]

private theorem eval_assertionOperand :
    eval (owner := .type_assertion) src call ctx pos
      (.choice (.ref .unary_expression) missingExpression) =
      recoverExpression src ctx pos (call .unary_expression ctx pos) := by
  rw [eval_choice, eval_ref, missingExpression_result]
  rfl

theorem eval_assertionEntry :
    eval src call ctx pos typeAssertion = assertionEntry src ctx pos call := by
  rw [assertionEntry]
  cases mode : ctx.mode with
  | tsx => exact typeAssertion_tsx mode
  | ts =>
    rw [typeAssertion, eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
      eval_mapWithContext, eval, tok, eval, mode]
    cases scan src pos .normal .ts with
    | error => rfl
    | ok left =>
      by_cases angle : left.kind = .less
      case neg => simp [angle, markReply]
      have ne : left.kind ≠ .eof := by rw [angle]; decide
      simp only [ite_eq_left (And.intro angle ne), ite_eq_left angle, reduceCtorEq, ↓reduceIte]
      rw [eval_cut, eval, eval_ref, assertionAfterType]
      cases call .type ctx left.span.stop with
      | fail why => cases why <;> rfl
      | hit ty next first =>
        dsimp only [cutReply, assertionClose]
        rw [eval, eval_assertionClose]
        cases scan src next .typeDelimiter ctx.mode with
        | error => rfl
        | ok right =>
          by_cases close : right.kind = .greater
          case neg => simp [close, markReply]
          simp only [ite_eq_left close, assertionFinish]
          rw [eval_assertionOperand]
          cases recoverExpression src ctx right.span.stop (call .unary_expression ctx right.span.stop) with
          | fail why => cases why <;> rfl
          | hit => simp [cutReply, markReply, Derivation.append]

theorem run_incremental_type_assertion (d : Nat) (on : extra .type_assertion = true) :
    run (incremental extra) src (d + 1) .type_assertion ctx pos =
      assertionEntry src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := typeAssertion) on rfl]
  exact eval_assertionEntry (call := run (incremental extra) src d)

end Spec.TypeScript.Full
