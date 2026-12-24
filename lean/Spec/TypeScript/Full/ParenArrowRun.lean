import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParenArrowChoice
import Spec.TypeScript.Full.ParenArrowRead

namespace Spec.TypeScript.Full

open Initial

def parenBodyScope (ctx : Context) (isAsync definite : Bool) : Context :=
  (if definite then ctx.enter .freshAssignment else ctx).enter (.conciseArrow isAsync)

def parenNeedsColon (ctx : Context) (definite : Bool) (head : ArrowHead) : Bool :=
  !definite && (!ctx.flags.allowArrowReturn && head.result.isSome)

def parenColon (src : Read.Input) (ctx : Context) (stop : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
  | .error _ => false
  | .ok t => t.kind == .colon

def parenArrowFinish (src : Read.Input) (ctx : Context) (pos : Nat) (isAsync definite : Bool)
    (head : ArrowHead) (first : Derivation) (body : Reply Node) : Reply Node :=
  match body with
  | .fail why => .fail why
  | .hit value stop last =>
    if parenNeedsColon ctx definite head && !parenColon src ctx stop then .fail .miss
    else arrowFinish ctx pos (parenArrowLabel isAsync head.types.isSome) head first (.hit value stop last)

def parenAfterHead (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (isAsync definite : Bool) (read : Reply ArrowHead) : Reply Node :=
  match (if definite then cutReply pos read else attemptReply read) with
  | .fail why => .fail why
  | .hit head stop first =>
    let inner := parenBodyScope ctx isAsync definite
    parenArrowFinish src ctx pos isAsync definite head first
      (recoverExpression src inner stop (call .concise_body inner stop))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem parenArrowFinish_missing (outer : Context) (p : Nat) (isAsync definite : Bool)
    (head : ArrowHead) (first : Derivation) :
    parenArrowFinish src outer p isAsync definite head first (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem parenAfterHead_hit (isAsync definite : Bool) (head : ArrowHead) (stop : Nat)
    (first : Derivation) :
    parenAfterHead src ctx pos call isAsync definite (.hit head stop first) =
      let inner := parenBodyScope ctx isAsync definite
      parenArrowFinish src ctx pos isAsync definite head first
        (recoverExpression src inner stop (call .concise_body inner stop)) := by
  cases definite <;> rfl

private theorem eval_parenColon :
    Doc.eval (owner := .arrow_function) src.entry src.bytes call ctx pos (.look (tok .colon)) =
      if parenColon src ctx pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval, tok, Doc.eval, parenColon]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases key : t.kind = .colon
    · simp [key]
    · simp [key, Failure.speculate]

private theorem delimited_types {isAsync generic : Bool} {head : ArrowHead}
    {stop : Nat} {tr : Derivation}
    (hit : Doc.eval src.entry src.bytes call ctx pos (delimitedArrowHead isAsync generic) = .hit head stop tr) :
    head.types.isSome = generic := by
  simp only [delimitedArrowHead] at hit
  obtain ⟨⟨_, _, types, _, _, _⟩, read, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, _, tail, _⟩ := Doc.eval_seq_hit.mp read
  obtain ⟨_, _, _, _, rest, _⟩ := Doc.eval_seq_hit.mp tail
  obtain ⟨_, _, _, selected, _, _⟩ := Doc.eval_seq_hit.mp rest
  cases generic <;> simp only [Bool.false_eq_true, ↓reduceIte] at selected
  all_goals
    obtain ⟨_, _, rfl⟩ := Doc.eval_map_hit.mp selected
    rfl

private theorem possible_paren (isAsync generic : Bool) :
    parenArrowSelected src ctx pos call isAsync generic false =
      parenAfterHead src ctx pos call isAsync false
        (Doc.eval src.entry src.bytes call ctx pos (delimitedArrowHead isAsync generic)) := by
  simp only [parenArrowSelected, parenArrowBranch, parenAfterHead, parenBodyScope,
    Bool.false_eq_true, ↓reduceIte]
  rw [possibleArrow, Doc.eval_mapWithContext, Doc.eval, Doc.eval, Doc.eval, Doc.eval_attempt]
  cases read : Doc.eval src.entry src.bytes call ctx pos (delimitedArrowHead isAsync generic) with
  | fail => rfl
  | hit head stop first =>
    have types := delimited_types read
    dsimp only [attemptReply]
    rw [eval_arrowBody (src := src)]
    cases recoverExpression src (ctx.enter (.conciseArrow isAsync)) stop
        (call .concise_body (ctx.enter (.conciseArrow isAsync)) stop) with
    | fail => rfl
    | hit value last tr =>
      cases free : ctx.flags.allowArrowReturn <;> cases typed : head.result.isSome <;>
        cases colon : parenColon src ctx last <;>
        simp [arrowNeedsColon, parenArrowFinish, parenNeedsColon, eval_parenColon (src := src),
          free, typed, colon, types, markReply, arrowFinish, Derivation.append]

private theorem definite_paren (isAsync generic : Bool) :
    parenArrowSelected src ctx pos call isAsync generic true =
      parenAfterHead src ctx pos call isAsync true
        (Doc.eval src.entry src.bytes call ctx pos (delimitedArrowHead isAsync generic)) := by
  simp only [parenArrowSelected, parenArrowBranch, parenAfterHead, parenBodyScope, ↓reduceIte]
  rw [Doc.eval_mapWithContext, Doc.eval_cut, Doc.eval]
  cases read : Doc.eval src.entry src.bytes call ctx pos (delimitedArrowHead isAsync generic) with
  | fail why => cases why <;> rfl
  | hit head stop first =>
    have types := delimited_types read
    dsimp only [cutReply]
    rw [Doc.eval_within, eval_arrowBody (src := src)]
    cases h : recoverExpression src ((ctx.enter .freshAssignment).enter (.conciseArrow isAsync)) stop
        (call .concise_body ((ctx.enter .freshAssignment).enter (.conciseArrow isAsync)) stop) with
    | hit => simp only [parenArrowFinish, types] <;> rfl
    | fail why =>
      cases why <;> try rfl
      exact False.elim (recoverExpression_committed h)

theorem parenArrowSelected_eq (d : Nat) (isAsync generic definite : Bool) :
    parenArrowSelected src ctx pos (Read.run (incremental extra) src d) isAsync generic definite =
      parenAfterHead src ctx pos (Read.run (incremental extra) src d) isAsync definite
        (parenArrowRead src ctx pos d isAsync generic (Read.run (incremental extra) src d)) := by
  rw [← eval_parenArrowRead (src := src)]
  cases definite
  · exact possible_paren isAsync generic
  · exact definite_paren isAsync generic

end Spec.TypeScript.Full
