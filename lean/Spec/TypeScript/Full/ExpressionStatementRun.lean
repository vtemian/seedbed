import Spec.TypeScript.Full.StatementOperandRun
import Spec.TypeScript.Full.ParenArrowRun
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def statementToken (k : TokenKind) : Bool :=
  k != .leftBrace && k != .kwFunction && k != .kwClass && k != .at

def statementLabel (src : Source) (ctx : Context) (t : Token) : Bool :=
  arrowName ctx t.kind && parenColon src ctx t.span.stop

def expressionStatementLead (src : Source) (ctx : Context) (t : Token) : Bool :=
  statementToken t.kind && startsExpressionAt src ctx t && !statementLabel src ctx t

def expressionStatementReply (src : Source) (ctx : Context) (pos d : Nat)
    (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if expressionStatementLead src ctx t then
      markReply .expression_statement "value" pos
        (statementValue src ctx d (statementExpressionNode ctx) (call .expression (ctx.enter .allowIn) pos))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem negativeLabel {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval (owner := .expression_statement) src call ctx pos
      (.negative (.seq referenceToken (tok .colon))) =
      if statementLabel src ctx t then .fail .miss else .hit () pos {} := by
  rw [eval_negative, eval_seq, referenceToken, eval, eval, hs]
  by_cases hn : NameRole.ordinary.accepts t.kind = true
  · cases hp : ctx.permitsReference t.kind with
    | false => simp [hn, NameRole.accepts_ne_eof hn, jsxEscape, hp, statementLabel, arrowName,
        bindReply, negativeReply]
    | true =>
      simp only [hn, NameRole.accepts_ne_eof hn, not_false_eq_true, and_self, ↓reduceIte,
        jsxEscape, Bool.false_eq_true, hp, statementLabel, arrowName, Bool.true_and,
        import_bind_hit, eval_importToken (by decide : TokenKind.colon ≠ .eof)]
      unfold importToken parenColon
      cases scan src t.span.stop .normal ctx.mode with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> simp [hc, prependReply, negativeReply, bindReply]
  · simp [hn, statementLabel, arrowName, bindReply, negativeReply]

private theorem eval_statementExpressionStart :
    eval src call ctx pos statementExpressionStart =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if expressionStatementLead src ctx t then .hit () pos {} else .fail .miss := by
  rw [statementExpressionStart, eval_map, eval_seq, eval, eval]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    unfold expressionStatementLead statementToken
    cases t.kind != .leftBrace && t.kind != .kwFunction && t.kind != .kwClass && t.kind != .at with
    | false => rfl
    | true =>
      simp only [↓reduceIte, bindReply_pure, eval_seq, expressionStart_result hs]
      cases he : startsExpressionAt src ctx t <;> cases hl : statementLabel src ctx t <;>
        simp [negativeLabel hs, he, hl, bindReply_pure, bindReply,
          Derivation.append]

theorem run_incremental_expression_statement (d : Nat) (on : extra .expression_statement = true) :
    run (incremental extra) src (d + 1) .expression_statement ctx pos =
      expressionStatementReply src ctx pos d (run (incremental extra) src d) := by
  rw [run, incremental_step (body := expressionStatement) on rfl]
  change eval src (run (incremental extra) src d) ctx pos expressionStatement = _
  rw [expressionStatement, eval_tag,
    ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_statementExpressionStart, eval_incremental_checkedStop,
    eval_within, eval_ref, bindReply_assoc, bindReply_pure, expressionStatementReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases expressionStatementLead src ctx t <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bindReply_pure] <;> rfl

end Spec.TypeScript.Full
