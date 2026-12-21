import Proofs.TypeScript.Parser.Bounds
import Proofs.TypeScript.Parser.ExpressionStep
import Proofs.TypeScript.Parser.NodeBody
import Proofs.TypeScript.Parser.PrimaryEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

theorem group_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : ExpressionSpec src depth) :
    group src s pos depth ⦃ r out => NodeBodyPost (specSource src) s r out
      (groupReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold group groupReply
  apply Post.bind (Parser.parser_take_spec s src pos .Normal .LeftParen h .primary_expression call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left t l _ ht vt _ hleft ⟨hl, _, he⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bind (ih t left.stop vt)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro p u n tr hu vu _ hr ⟨_, hn⟩
  have hb := (run_safe grammar (specSource src) depth.val .expression (.root (specMode t.mode))
    left.stop.val he n _ tr hr).bounds
  simp [← hu]
  apply Post.bind (Parser.parser_take_spec u src p.span.stop .Normal .RightParen vu
    .primary_expression call)
  · intro e v
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right v r _ _ vv ha _ ⟨hrr, hstop, hhi⟩
  have hlo := (tok_bounds hleft).1.le.trans (hb.1.trans hstop.le)
  simp only [hl, specSpan] at hlo
  have child := hn.grow (b := v.arena) ha
  unfold Means at child
  simp [hl, hrr]
  apply Parser.parser_node_body _ _ _ _ _ h32 vv
  simp [decodeNode, decodeKind, specSpan, child, hlo, hhi]

end seedbed_typescript.parser.postfix
