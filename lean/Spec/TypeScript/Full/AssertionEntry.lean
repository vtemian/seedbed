import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def assertionClose (src : Read.Input) (ctx : Context) (pos : Nat) (left : Token) (ty : Node)
    (next : Nat) (first : Derivation) (read : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .typeDelimiter with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .greater then
      assertionFinish ctx pos left ty first right
        (recoverExpression src ctx right.span.stop (read right.span.stop))
    else .fail (.syntaxError right.span.start)

def assertionAfterType (src : Read.Input) (ctx : Context) (pos : Nat) (left : Token)
    (child : Reply Node) (read : Nat → Reply Node) : Reply Node :=
  match cutReply left.span.stop child with
  | .fail why => .fail why
  | .hit ty next first => assertionClose src ctx pos left ty next first read

def assertionEntry (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  if ctx.mode = .tsx then .fail .miss else
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok left =>
      if left.kind = .less then
        assertionAfterType src ctx pos left (call .type ctx left.span.stop)
          (call .unary_expression ctx)
      else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem assertionFinish_missing (start : Nat) (left : Token) (ty : Node)
    (first : Derivation) (right : Token) :
    assertionFinish ctx start left ty first right (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem eval_assertionClose :
    Doc.eval (owner := .type_assertion) src.entry src.bytes call ctx pos typeArgumentClose =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .greater then .hit t t.span.stop { tokens := [t] }
        else .fail (.syntaxError t.span.start) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
  | error => simp [typeArgumentClose, Doc.eval, hs]
  | ok t =>
    by_cases hk : t.kind = .greater <;>
      simp [typeArgumentClose, Doc.eval, hs, hk, Derivation.append]

private theorem eval_assertionOperand :
    Doc.eval (owner := .type_assertion) src.entry src.bytes call ctx pos
      (.choice (.ref .unary_expression) missingExpression) =
      recoverExpression src ctx pos (call .unary_expression ctx pos) := by
  rw [Doc.eval_choice, Doc.eval_ref, missingExpression_result]
  rfl

theorem eval_assertionEntry :
    Doc.eval src.entry src.bytes call ctx pos typeAssertion = assertionEntry src ctx pos call := by
  rw [assertionEntry]
  cases mode : ctx.mode with
  | tsx => exact typeAssertion_tsx mode
  | ts =>
    rw [typeAssertion, Doc.eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode]),
      Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, mode]
    cases Doc.Reader.scan ⟨.ts, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok left =>
      by_cases angle : left.kind = .less
      case neg => simp [angle, markReply]
      have ne : left.kind ≠ .eof := by rw [angle]; decide
      simp only [ite_eq_left (And.intro angle ne), ite_eq_left angle, reduceCtorEq, ↓reduceIte]
      rw [Doc.eval_cut, Doc.eval, Doc.eval_ref, assertionAfterType]
      cases call .type ctx left.span.stop with
      | fail why => cases why <;> rfl
      | hit ty next first =>
        dsimp only [cutReply, assertionClose]
        rw [Doc.eval, eval_assertionClose (src := src)]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .typeDelimiter with
        | error => rfl
        | ok right =>
          by_cases close : right.kind = .greater
          case neg => simp [close, markReply]
          simp only [ite_eq_left close, assertionFinish]
          rw [eval_assertionOperand (src := src)]
          cases recoverExpression src ctx right.span.stop (call .unary_expression ctx right.span.stop) with
          | fail why => cases why <;> rfl
          | hit => simp [cutReply, markReply, Derivation.append]

theorem run_incremental_type_assertion (d : Nat) (on : extra .type_assertion = true) :
    Read.run (incremental extra) src (d + 1) .type_assertion ctx pos =
      if src.language.typed then assertionEntry src ctx pos (Read.run (incremental extra) src d)
      else .fail .miss := by
  rw [Read.incremental_angle (body := typeAssertion) on rfl rfl]
  split
  case isFalse => rfl
  exact eval_assertionEntry (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
