import Spec.TypeScript.Full.ParenArrowChoice
import Spec.TypeScript.Full.ParenArrowRead

namespace Spec.TypeScript.Full

open Initial

def parenBodyScope (ctx : Context) (isAsync definite : Bool) : Context :=
  (if definite then ctx.enter .freshAssignment else ctx).enter (.conciseArrow isAsync)

def parenNeedsColon (ctx : Context) (definite : Bool) (head : ArrowHead) : Bool :=
  !definite && (!ctx.flags.allowArrowReturn && head.result.isSome)

def parenColon (src : Source) (ctx : Context) (stop : Nat) : Bool :=
  match scan src stop .normal ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .colon

def parenArrowFinish (src : Source) (ctx : Context) (pos : Nat) (isAsync definite : Bool)
    (head : ArrowHead) (first : Derivation) (body : Reply Node) : Reply Node :=
  match body with
  | .fail why => .fail why
  | .hit value stop last =>
    if parenNeedsColon ctx definite head && !parenColon src ctx stop then .fail .miss
    else arrowFinish ctx pos (parenArrowLabel isAsync) head first (.hit value stop last)

def parenAfterHead (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (isAsync definite : Bool) (read : Reply ArrowHead) : Reply Node :=
  match (if definite then cutReply pos read else attemptReply read) with
  | .fail why => .fail why
  | .hit head stop first =>
    let inner := parenBodyScope ctx isAsync definite
    parenArrowFinish src ctx pos isAsync definite head first
      (recoverExpression src inner stop (call .concise_body inner stop))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem parenArrowFinish_missing (outer : Context) (p : Nat) (isAsync definite : Bool)
    (head : ArrowHead) (first : Derivation) :
    parenArrowFinish src outer p isAsync definite head first (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases scan src pos .normal ctx.mode <;> rfl

theorem parenAfterHead_hit (isAsync definite : Bool) (head : ArrowHead) (stop : Nat)
    (first : Derivation) :
    parenAfterHead src ctx pos call isAsync definite (.hit head stop first) =
      let inner := parenBodyScope ctx isAsync definite
      parenArrowFinish src ctx pos isAsync definite head first
        (recoverExpression src inner stop (call .concise_body inner stop)) := by
  cases definite <;> rfl

private theorem eval_parenColon :
    eval (owner := .arrow_function) src call ctx pos (.look (tok .colon)) =
      if parenColon src ctx pos then .hit () pos {} else .fail .miss := by
  rw [eval, tok, eval, parenColon]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases key : t.kind = .colon
    · simp [key]
    · simp [key, Failure.speculate]

private theorem possible_paren (isAsync : Bool) :
    parenArrowSelected src ctx pos call isAsync false =
      parenAfterHead src ctx pos call isAsync false
        (eval src call ctx pos (delimitedArrowHead isAsync false)) := by
  simp only [parenArrowSelected, parenArrowBranch, parenAfterHead, parenBodyScope,
    Bool.false_eq_true, ↓reduceIte]
  rw [possibleArrow, eval_mapWithContext, eval, eval, eval, eval_attempt]
  cases attemptReply (eval src call ctx pos (delimitedArrowHead isAsync false)) with
  | fail => rfl
  | hit head stop first =>
    dsimp only
    rw [eval_arrowBody]
    cases recoverExpression src (ctx.enter (.conciseArrow isAsync)) stop
        (call .concise_body (ctx.enter (.conciseArrow isAsync)) stop) with
    | fail => rfl
    | hit value last tr =>
      cases free : ctx.flags.allowArrowReturn <;> cases typed : head.result.isSome <;>
        cases colon : parenColon src ctx last <;>
        simp [arrowNeedsColon, parenArrowFinish, parenNeedsColon, eval_parenColon,
          free, typed, colon, markReply, arrowFinish, Derivation.append]

private theorem definite_paren (isAsync : Bool) :
    parenArrowSelected src ctx pos call isAsync true =
      parenAfterHead src ctx pos call isAsync true
        (eval src call ctx pos (delimitedArrowHead isAsync false)) := by
  simp only [parenArrowSelected, parenArrowBranch, parenAfterHead, parenBodyScope, ↓reduceIte]
  rw [eval_mapWithContext, eval_cut, eval]
  cases eval src call ctx pos (delimitedArrowHead isAsync false) with
  | fail why => cases why <;> rfl
  | hit head stop first =>
    dsimp only [cutReply]
    rw [eval_within, eval_arrowBody]
    cases h : recoverExpression src ((ctx.enter .freshAssignment).enter (.conciseArrow isAsync)) stop
        (call .concise_body ((ctx.enter .freshAssignment).enter (.conciseArrow isAsync)) stop) with
    | hit => rfl
    | fail why =>
      cases why <;> try rfl
      exact False.elim (recoverExpression_committed h)

theorem parenArrowSelected_eq (d : Nat) (isAsync definite : Bool) :
    parenArrowSelected src ctx pos (run (incremental extra) src d) isAsync definite =
      parenAfterHead src ctx pos (run (incremental extra) src d) isAsync definite
        (parenArrowRead src ctx pos d isAsync (run (incremental extra) src d)) := by
  rw [← eval_parenArrowRead]
  cases definite
  · exact possible_paren isAsync
  · exact definite_paren isAsync

end Spec.TypeScript.Full
