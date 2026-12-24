import Proofs.TypeScript.Parser.Expressions
import Proofs.TypeScript.Parser.StatementEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.statement

open Spec.TypeScript Spec.TypeScript.Initial

theorem expression_statement_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    expression_statement src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (expressionStatementReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  unfold expression_statement expressionStatementReply
  apply Post.bindCommitted (expression.parse_expression_spec src s pos depth h h32)
  · intro _ _
    apply bindReply_ne_miss (cut_ne_miss _ _)
    intros
    simp
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro p t x _ ht vt _ _ hx
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bindCut p.span.stop (Parser.parser_take_spec t src p.span.stop .Normal .Semicolon
    vt .statement (run grammar (specSource src) depth.val))
  · intro e u
    cases e <;> simp [error.cut, cutError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro semi u tok _ _ vu ha _ ⟨hs, hgt, hhi⟩
  have hstart := hx.bounds.1.trans hgt.le
  have hvalue := hx.2.grow (b := u.arena) ha
  unfold Means at hvalue
  simp [error.cut, hs, hx.1, specSpan]
  apply Parser.parser_node_body _ _ _ _ _ h32 vu
  simp [decodeNode, decodeKind, specSpan, hstart, hhi, hvalue]

end seedbed_typescript.parser.statement
