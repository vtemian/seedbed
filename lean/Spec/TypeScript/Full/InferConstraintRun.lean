import Spec.TypeScript.Full.AnnotationRun
import Spec.TypeScript.Full.InferTypeEval
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def inferOperand (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  typeOperandReply src ctx pos (call .type (ctx.enter .conditionalBound) pos)

def inferBoundFinish (src : Source) (ctx : Context) (pos : Nat) (kw : Token)
    (child : Reply Node) : Reply (Option Node) :=
  match cutReply kw.span.stop child with
  | .fail why => .fail why
  | .hit value stop tr =>
    match scan src stop .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok next =>
      if ctx.flags.allowConditionalType && next.kind == .question then .hit none pos {}
      else .hit (some value) stop
        ⟨kw :: tr.tokens, ⟨.infer_type, "constraint", pos, stop⟩ :: tr.marks⟩

def inferBound (src : Source) (ctx : Context) (pos : Nat) (kw : Token)
    (call : Call Value) : Reply (Option Node) :=
  if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
    .fail (.syntaxError kw.span.start)
  else inferBoundFinish src ctx pos kw (inferOperand src ctx kw.span.stop call)

def inferQuestion (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .question

def inferAfterReview (src : Source) (ctx : Context) (pos : Nat) (kw : Token)
    (call : Call Value) (trial : Reply Node) : Reply (Option Node) :=
  match trial with
  | .hit _ stop _ =>
    if inferQuestion src ctx stop then .hit none pos {} else inferBound src ctx pos kw call
  | .fail why =>
    match why.speculate with
    | .miss => inferBound src ctx pos kw call
    | other => .fail other

def inferConstraintReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwExtends then
      if !ctx.flags.typeProbe && ctx.flags.allowConditionalType && kw.precedingLineBreak then
        inferAfterReview src ctx pos kw call
          (inferOperand src (ctx.enter .typeProbe) kw.span.stop call)
      else inferBound src ctx pos kw call
    else .hit none pos {}

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {kw : Token}

theorem eval_conditionalOperand_reply {r : Rule} (scope : Scope) :
    eval src call ctx pos (conditionalOperand (r := r) scope) =
      typeOperandReply src ctx pos (call .type (ctx.enter scope) pos) := by
  cases probe : ctx.flags.typeProbe with
  | false => rw [conditionalOperand_strict probe]; simp [typeOperandReply, probe]
  | true =>
    cases hs : scan src pos .typeDelimiter ctx.mode with
    | error =>
      simp [conditionalOperand, typeOperandReply, missingTypeAt, typeOperandEnd, eval, probe, hs]
    | ok t =>
      cases boundary : typeOperandBoundary t.kind <;>
        simp [conditionalOperand, typeOperandReply, Node.missingType, missingTypeAt,
          typeOperandEnd, eval, probe, hs, boundary, Derivation.append]

private theorem eval_inferOperand :
    eval src call ctx pos (conditionalOperand (r := .infer_type) .conditionalBound) =
      inferOperand src ctx pos call := eval_conditionalOperand_reply .conditionalBound

private theorem inferSkip {why : Failure}
    (h : eval src call ctx pos (.negative discardedConstraint) = .fail why) :
    eval src call ctx pos (opt inferConstraint) = optReply pos (.fail why) := by
  rw [eval_opt, inferConstraint, eval_tag, ite_eq_left (by rfl), eval, eval,
    inferAttempt, eval, eval, h]
  rfl

private theorem inferKeep
    (hs : scan src pos .normal ctx.mode = .ok kw) (hk : kw.kind = .kwExtends)
    (keep : eval src call ctx pos (.negative discardedConstraint) = .hit () pos {}) :
    eval src call ctx pos (opt inferConstraint) = inferBound src ctx pos kw call := by
  have clear := (negative_iff src call ctx pos discardedConstraint).mp keep
  have same : eval src call ctx pos inferAttempt = eval src call ctx pos inferCandidate :=
    negative_continue src call ctx pos _ _ clear
  rw [eval_opt, inferConstraint, eval_tag, ite_eq_left (by rfl), eval, eval, same,
    inferCandidate, eval, eval_typeKeyword .kwExtends (by decide), hs, inferBound]
  simp only [ite_eq_left hk]
  by_cases escaped : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
  · simp only [ite_eq_left escaped]; rfl
  simp only [ite_eq_right escaped, inferBoundFinish, eval_cut, eval_inferOperand]
  cases inferOperand src ctx kw.span.stop call with
  | fail why => cases why <;> rfl
  | hit v stop tr =>
    simp only [cutReply]
    cases hn : scan src stop .normal ctx.mode with
    | error => simp [eval, hn, markReply, optReply]
    | ok next =>
      cases cond : ctx.flags.allowConditionalType <;> by_cases q : next.kind = .question <;>
        simp [eval, hn, cond, q, markReply, optReply, Derivation.append]

private theorem check_discarded
    (hs : scan src pos .normal ctx.mode = .ok kw) (hk : kw.kind = .kwExtends)
    (check : (!ctx.flags.typeProbe && ctx.flags.allowConditionalType &&
      kw.precedingLineBreak) = true) :
    eval src call ctx pos (.negative discardedConstraint) =
      match inferOperand src (ctx.enter .typeProbe) kw.span.stop call with
      | .fail why =>
        match why.speculate with
        | .miss => .hit () pos {}
        | other => .fail other
      | .hit _ stop _ =>
        if inferQuestion src ctx stop then .fail .miss else .hit () pos {} := by
  have takeExtends : kw.kind = .kwExtends ∧ kw.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
  rw [eval_negative, discardedConstraint, eval, eval, tok, eval, hs]
  simp only [ite_eq_left takeExtends, ite_eq_left check]
  rw [eval, eval_within, eval_inferOperand]
  cases inferOperand src (ctx.enter .typeProbe) kw.span.stop call with
  | fail why => cases why <;> rfl
  | hit v stop tr =>
    cases hn : scan src stop .normal ctx.mode with
    | error => simp [tok, eval, hn, negativeReply, inferQuestion]
    | ok next =>
      by_cases q : next.kind = .question <;> simp [tok, eval, hn, q, negativeReply, inferQuestion]

private theorem review_constraint
    (hs : scan src pos .normal ctx.mode = .ok kw) (hk : kw.kind = .kwExtends)
    (check : (!ctx.flags.typeProbe && ctx.flags.allowConditionalType &&
      kw.precedingLineBreak) = true) :
    eval src call ctx pos (opt inferConstraint) =
      inferAfterReview src ctx pos kw call
        (inferOperand src (ctx.enter .typeProbe) kw.span.stop call) := by
  have look := check_discarded (call := call) hs hk check
  unfold inferAfterReview
  cases trial : inferOperand src (ctx.enter .typeProbe) kw.span.stop call with
  | fail why =>
    rw [trial] at look
    cases why <;> first | exact inferKeep hs hk look | exact inferSkip look
  | hit v stop tr =>
    rw [trial] at look
    by_cases found : inferQuestion src ctx stop = true
    · simp only [ite_eq_left found] at look ⊢
      exact inferSkip look
    · simp only [ite_eq_right found] at look ⊢
      exact inferKeep hs hk look

private theorem inferAbsent {why : Failure}
    (look : eval src call ctx pos (.look discardedConstraint) = .fail .miss)
    (miss : eval src call ctx pos (typeKeyword (r := .infer_type) .kwExtends) = .fail why) :
    eval src call ctx pos (opt inferConstraint) = optReply pos (.fail why) := by
  have same : eval src call ctx pos inferAttempt = eval src call ctx pos inferCandidate :=
    negative_continue src call ctx pos _ _ look
  rw [eval_opt, inferConstraint, eval_tag, ite_eq_left (by rfl), eval, eval, same,
    inferCandidate, eval, miss]
  rfl

theorem eval_inferConstraint :
    eval src call ctx pos (opt inferConstraint) = inferConstraintReply src ctx pos call := by
  rw [inferConstraintReply]
  cases hs : scan src pos .normal ctx.mode with
  | error e =>
    apply inferAbsent (why := .lexical e)
    · rw [eval_look, discardedConstraint, eval, eval, tok, eval, hs]
      rfl
    · rw [eval_typeKeyword .kwExtends (by decide), hs]
  | ok kw =>
    by_cases hk : kw.kind = .kwExtends
    case neg =>
      simp only [ite_eq_right hk]
      apply inferAbsent (why := .miss)
      · exact discardedConstraint_skip hs (.inr (.inr (.inr hk)))
      · rw [eval_typeKeyword .kwExtends (by decide), hs]
        simp only [ite_eq_right hk]
    simp only [ite_eq_left hk]
    by_cases check : (!ctx.flags.typeProbe && ctx.flags.allowConditionalType &&
        kw.precedingLineBreak) = true
    · rw [ite_eq_left check]; exact review_constraint hs hk check
    rw [ite_eq_right check]
    apply inferKeep hs hk
    have takeExtends : kw.kind = .kwExtends ∧ kw.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
    rw [eval_negative, discardedConstraint, eval, eval, tok, eval, hs]
    simp only [ite_eq_left takeExtends, ite_eq_right check]
    rfl

end Spec.TypeScript.Full
