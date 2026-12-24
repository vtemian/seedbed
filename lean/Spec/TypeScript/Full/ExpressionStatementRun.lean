import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementOperandRun
import Spec.TypeScript.Full.ParenArrowRun
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def statementToken (k : TokenKind) : Bool :=
  k != .leftBrace && k != .kwFunction && k != .kwClass && k != .at

def statementLabel (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  arrowName ctx t.kind && parenColon src ctx t.span.stop

def expressionStatementLead (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  statementToken t.kind && startsExpressionAt src ctx t && !statementLabel src ctx t

def expressionStatementReply (src : Read.Input) (ctx : Context) (pos d : Nat)
    (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if expressionStatementLead src ctx t then
      markReply .expression_statement "value" pos
        (statementValue src ctx d (statementExpressionNode ctx) (call .expression (ctx.enter .allowIn) pos))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem negativeLabel {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := .expression_statement) src.entry src.bytes call ctx pos
      (.negative (.seq referenceToken (tok .colon))) =
      if statementLabel src ctx t then .fail .miss else .hit () pos {} := by
  rw [Doc.eval_negative, Doc.eval_seq, referenceToken, Doc.eval, Doc.eval, hs]
  by_cases hn : NameRole.ordinary.accepts t.kind = true
  · cases hp : ctx.permitsReference t.kind with
    | false => simp [hn, NameRole.accepts_ne_eof hn, jsxEscape, hp, statementLabel, arrowName,
        bindReply, negativeReply]
    | true =>
      simp [hn, NameRole.accepts_ne_eof hn, hp, jsxEscape, statementLabel, arrowName,
        import_bind_hit, eval_importToken (src := src) (by decide : TokenKind.colon ≠ .eof)]
      unfold importToken parenColon
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => rfl
      | ok next =>
        by_cases hc : next.kind = .colon <;> simp [hc, prependReply, negativeReply, bindReply]
  · simp [hn, statementLabel, arrowName, bindReply, negativeReply]

private theorem eval_statementExpressionStart :
    Doc.eval src.entry src.bytes call ctx pos statementExpressionStart =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => if expressionStatementLead src ctx t then .hit () pos {} else .fail .miss := by
  rw [statementExpressionStart, Doc.eval_map, Doc.eval_seq, Doc.eval, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    unfold expressionStatementLead statementToken
    cases first : t.kind != .leftBrace && t.kind != .kwFunction && t.kind != .kwClass && t.kind != .at with
    | false => simp [first, bindReply]
    | true =>
      simp only [first, ↓reduceIte, bindReply_pure, Doc.eval_seq, expressionStart_result hs]
      cases he : startsExpressionAt src ctx t <;> cases hl : statementLabel src ctx t <;>
        simp [negativeLabel hs, hl, bindReply,
          Derivation.append]

theorem run_incremental_expression_statement (d : Nat) (on : extra .expression_statement = true) :
    Read.run (incremental extra) src (d + 1) .expression_statement ctx pos =
      expressionStatementReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := expressionStatement) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos expressionStatement = _
  rw [expressionStatement, Doc.eval_tag,
    ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_statementExpressionStart (src := src), eval_incremental_checkedStop (src := src),
    Doc.eval_within, Doc.eval_ref, bindReply_assoc, bindReply_pure, expressionStatementReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases lead : expressionStatementLead src ctx t <;>
      simp only [lead, Bool.false_eq_true, ↓reduceIte, bindReply_pure] <;> rfl

end Spec.TypeScript.Full
