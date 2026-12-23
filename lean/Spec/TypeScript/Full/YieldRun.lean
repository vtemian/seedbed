import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeFollowEval
import Spec.TypeScript.Full.YieldEval

namespace Spec.TypeScript.Full

open Initial

def yieldBareReply (ctx : Context) (pos : Nat) (keyword : Token) : Reply Node :=
  .hit (Node.inContext ctx keyword.span .yieldExpression (.optional none (.optional none .nil)))
    keyword.span.stop ⟨[keyword], [⟨.yield_expression, "bare", pos, keyword.span.stop⟩]⟩

def yieldOperandReply (ctx : Context) (start : Nat) (star : Option Span) (operand : Nat)
    (child : Reply Node) : Reply Node :=
  match cutReply operand child with
  | .fail why => .fail why
  | .hit value stop tr =>
    let op := star.map (fun span => Node.inContext ctx span .asteriskToken .nil)
    .hit (Node.inContext ctx ⟨start, value.span.stop⟩ .yieldExpression
      (.optional op (.optional (some value) .nil))) stop tr

def yieldFinish (ctx : Context) (pos : Nat) (keyword : Token) (star : Option Token)
    (child : Reply Node) : Reply Node :=
  markReply .yield_expression (if star.isSome then "delegate" else "value") pos
    (prependReply { tokens := keyword :: star.toList }
      (yieldOperandReply ctx keyword.span.start (star.map Token.span) (star.getD keyword).span.stop child))

def yieldReply (src : Source) (ctx : Context) (pos : Nat)
    (assignment : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok keyword =>
    if keyword.kind = .kwYield then
      match scan src keyword.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if ctx.flags.yieldContext || sameLineOperand next then
          if next.precedingLineBreak || !startsExpressionAt src ctx next then
            yieldBareReply ctx pos keyword
          else if next.kind = .star then
            yieldFinish ctx pos keyword (some next) (assignment next.span.stop)
          else yieldFinish ctx pos keyword none (assignment keyword.span.stop)
        else .fail .miss
    else .fail .miss

variable {extra : Rule → Bool} {src : Source} {call : Call Value} {ctx : Context}
  {pos : Nat} {t next : Token}

theorem startsExpressionAt_import (hk : t.kind = .kwImport) :
    startsExpressionAt src ctx t =
      match scan src t.span.stop .normal ctx.mode with
      | .error _ => false
      | .ok after => after.kind == .leftParen || after.kind == .less || after.kind == .dot := by
  rw [startsExpressionAt, hk, show expressionLead ctx .kwImport = false by
    rw [expressionLead, binaryLead] <;> decide +kernel]
  cases scan src t.span.stop .normal ctx.mode <;> rfl

theorem startsExpressionAt_other (hk : t.kind ≠ .kwImport) :
    startsExpressionAt src ctx t = expressionLead ctx t.kind := by
  simp [startsExpressionAt, hk]

theorem yieldFinish_pending (star : Option Token) (r : Rule) :
    yieldFinish ctx pos t star (.fail (.pending r)) = .fail (.pending r) := rfl

theorem yieldOperandReply_committed (start : Nat) (star : Option Span) (operand : Nat)
    (child : Reply Node) : yieldOperandReply ctx start star operand child ≠ .fail .miss := by
  cases child with
  | hit => simp [yieldOperandReply, cutReply]
  | fail why => cases why <;> simp [yieldOperandReply, cutReply]

private theorem yieldFinish_choice (star : Option Token) (child fallback : Reply Node) :
    choiceReply (yieldFinish ctx pos t star child) fallback = yieldFinish ctx pos t star child := by
  cases child with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem yieldHead_failure {why : Failure}
    (hh : eval src call ctx pos yieldHead = .fail why) :
    eval src call ctx pos yieldExpression = .fail why := by
  have hi : eval src call ctx pos yieldInline = .fail why := by rw [yieldInline, eval, hh]
  simp only [yieldExpression, eval_choice, yieldDelegate, yieldValue, yieldBare, eval_tag,
    eval_mapWithContext, eval_seq, hi, hh]
  cases why <;> rfl

private theorem yieldDelegate_result
    (hi : eval src call ctx pos yieldInline = .hit (t, next) t.span.stop { tokens := [t] })
    (hn : scan src t.span.stop .normal ctx.mode = .ok next) :
    eval src call ctx pos yieldDelegate =
      if next.kind = .star then yieldFinish ctx pos t (some next)
        (call .assignment_expression (ctx.enter .freshAssignment) next.span.stop)
      else .fail .miss := by
  rw [yieldDelegate, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, hi]
  dsimp only
  rw [eval, tok, eval, hn]
  by_cases hk : next.kind = .star
  · have hs : next.kind = .star ∧ next.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
    simp only [ite_eq_left hs, ite_eq_left hk, eval_cut, eval_within, eval_ref]
    cases call .assignment_expression (ctx.enter .freshAssignment) next.span.stop with
    | hit => rfl
    | fail why => cases why <;> rfl
  · simp [hk, markReply]

private theorem yieldValue_result
    (hi : eval src call ctx pos yieldInline = .hit (t, next) t.span.stop { tokens := [t] })
    (hn : scan src t.span.stop .normal ctx.mode = .ok next) :
    eval src call ctx pos yieldValue =
      if startsExpressionAt src ctx next then yieldFinish ctx pos t none
        (call .assignment_expression (ctx.enter .freshAssignment) t.span.stop)
      else .fail .miss := by
  rw [yieldValue, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, hi]
  dsimp only
  rw [eval, expressionStart_result hn]
  cases startsExpressionAt src ctx next with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_cut, eval_within, eval_ref]
    cases call .assignment_expression (ctx.enter .freshAssignment) t.span.stop with
    | hit => rfl
    | fail why => cases why <;> rfl

theorem eval_yieldExpression :
    eval src call ctx pos yieldExpression =
      yieldReply src ctx pos (call .assignment_expression (ctx.enter .freshAssignment)) := by
  rw [yieldReply]
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    apply yieldHead_failure
    simp [yieldHead, tok, eval, hs]
  | ok t =>
    by_cases hk : t.kind = .kwYield
    · simp only [ite_eq_left hk]
      cases hn : scan src t.span.stop .normal ctx.mode with
      | error =>
        apply yieldHead_failure
        simp [yieldHead, tok, eval, hs, hk, hn]
      | ok next =>
        dsimp only
        have hh : eval src call ctx pos yieldHead =
            if ctx.flags.yieldContext || sameLineOperand next then
              .hit (t, next) t.span.stop { tokens := [t] }
            else .fail .miss := by
          simp [yieldHead, tok, eval, hs, hk, hn, Derivation.append]
        cases hg : ctx.flags.yieldContext || sameLineOperand next with
        | false =>
          simp only [hg, Bool.false_eq_true, ↓reduceIte] at hh
          exact yieldHead_failure hh
        | true =>
          simp only [hg, ↓reduceIte] at hh
          cases hb : next.precedingLineBreak with
          | true =>
            have hy : ctx.flags.yieldContext = true := by simpa [sameLineOperand, hb] using hg
            exact yieldExpression_lineBreak hs hk hn hy hb
          | false =>
            have hi : eval src call ctx pos yieldInline =
                .hit (t, next) t.span.stop { tokens := [t] } := by
              rw [yieldInline, eval, hh]
              simp [hb]
            have bare : eval src call ctx pos yieldBare = yieldBareReply ctx pos t := by
              rw [yieldBare, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, hh]
              rfl
            rw [yieldExpression, eval_choice, eval_choice, yieldDelegate_result hi hn,
              yieldValue_result hi hn, bare]
            by_cases star : next.kind = .star
            · have start : startsExpressionAt src ctx next = true := by
                rw [startsExpressionAt, star, show expressionLead ctx .star = true by
                  rw [expressionLead, binaryLead] <;> decide +kernel]
                simp
              simp only [ite_eq_left star, start, yieldFinish_choice]; rfl
            · simp only [ite_eq_right star]
              cases startsExpressionAt src ctx next with
              | false => rfl
              | true =>
                exact yieldFinish_choice (ctx := ctx) (pos := pos) (t := t) none
                  (call .assignment_expression (ctx.enter .freshAssignment) t.span.stop)
                  (yieldBareReply ctx pos t)
    · simp only [ite_eq_right hk]
      apply yieldHead_failure
      simp [yieldHead, tok, eval, hs, hk]

theorem run_incremental_yield (d : Nat) (hy : extra .yield_expression = true) :
    run (incremental extra) src (d + 1) .yield_expression ctx pos =
      yieldReply src ctx pos
        (run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment)) := by
  rw [run, incremental_step (body := yieldExpression) hy rfl]
  exact eval_yieldExpression (call := run (incremental extra) src d)

end Spec.TypeScript.Full
