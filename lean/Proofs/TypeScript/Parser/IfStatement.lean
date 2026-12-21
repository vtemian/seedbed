import Proofs.TypeScript.Parser.Expressions
import Proofs.TypeScript.Parser.StatementEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.statement

open Spec.TypeScript Spec.TypeScript.Initial

theorem conditional_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : NodeSpec parse_statement (fun call => call .statement) src depth) :
    conditional src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (conditionalReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold conditional conditionalReply
  apply Post.bindCommitted (Parser.parser_take_spec s src pos .Normal .KwIf h .statement call)
  · repeat (intro _ _; apply bindReply_ne_miss (cut_ne_miss _ _))
    intros
    simp
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro kw t k _ ht vt _ hkw ⟨hk, _, _⟩
  have hstart := (tok_bounds hkw).1.le
  simp only [hk, specSpan] at hstart
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply Post.bindCut kw.stop (Parser.parser_take_spec t src kw.stop .Normal .LeftParen vt
    .statement call)
  · intro e u
    cases e <;> simp [error.cut, cutError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro left u _ _ hu vu _ _ ⟨_, hl, he⟩
  simp [error.cut, ← hu]
  apply Post.bindCut left.stop (expression.parse_expression_spec src u left.stop depth vu h32)
  · intro e v
    cases e <;> simp [cutError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro condition v x tr hv vv _ hx hcond
  have hmid := (run_safe grammar (specSource src) depth.val .expression (.root (specMode u.mode))
    left.stop.val he x _ tr hx).bounds.1
  simp [← hv]
  apply Post.bindCut condition.span.stop (Parser.parser_take_spec v src condition.span.stop
    .Normal .RightParen vv .statement call)
  · intro e w
    cases e <;> simp [cutError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro right w _ _ hw vw a _ ⟨_, hr, hq⟩
  simp [← hw]
  apply Post.bindCut right.stop (ih w right.stop vw)
  · intro e z
    cases e <;> simp [cutError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro yes z y tr _ vz b hy ⟨hs, hbody⟩
  have hstop := (run_safe grammar (specSource src) depth.val .statement (.root (specMode w.mode))
    right.stop.val hq y _ tr hy).bounds
  have hlo := hstart.trans (hl.le.trans (hmid.trans (hr.le.trans hstop.1)))
  have child := hcond.2.grow (b := z.arena) (a.trans b)
  unfold Means at child hbody
  simp [hk, hs, specSpan]
  apply Parser.parser_node_body _ _ _ _ _ h32 vz
  simp [decodeNode, decodeKind, specSpan, hlo, hstop.2, child, hbody]

end seedbed_typescript.parser.statement
