import Proofs.TypeScript.Parser.DriverArrowNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_read

open Spec.TypeScript

theorem read_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync : Bool) (hm : ctx.mode = specMode mode)
    (hc : q.context = full.project ctx) :
    read src mode q isAsync ⦃ r => ReadPost (specSource src) ctx q.pos r
      (Initial.attemptReply
        (Full.simpleArrowRead (specSource src) ctx q.pos.val q.depth.val isAsync)) ⦄ := by
  unfold read
  apply WP.spec_bind (names_spec src mode q ctx isAsync hm hc)
  intro pair hp
  cases pair with
  | Err e =>
    cases e <;> try exact False.elim hp
    all_goals
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact hp
  | Ok value =>
    obtain ⟨modifier, param⟩ := value
    obtain ⟨seen, input, before, tokens, answer⟩ := hp
    rw [answer]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    next =>
      have hd : q.depth.val < 2 := by scalar_tac
      simp only [WP.spec_ok, Full.simpleFinish, Full.arrowParameter, ite_eq_left hd]
      rfl
    next =>
      have hd : ¬q.depth.val < 2 := by scalar_tac
      simp only [hc, arrow_probe.name_eq, Std.bind_ok, Full.simpleFinish, Full.arrowParameter,
        ite_eq_right hd, Full.nameReply, input,
        show (specToken param).kind = specTokenKind param.kind by rfl]
      cases Full.arrowName ctx (specTokenKind param.kind)
      case false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rfl
      obtain ⟨item, eq, hs⟩ := peek_eq src mode param.span.stop ctx hm
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eq, Std.bind_ok,
        Full.singleParameterReply, bind_hit,
        show (specToken param).span.stop = param.span.stop.val by rfl,
        Full.arrowMarker, hs]
      cases item with
      | Err e =>
        simp [peekResult, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specScan]
        rfl
      | Ok marker =>
        simp only [specScan] at hs
        simp only [peekResult, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, kind_ne,
          yield_expression.preceding_line_break_eq, specScan,
          show specTokenKind .Arrow = .arrow by rfl,
          show (specToken marker).kind = specTokenKind marker.kind by rfl]
        by_cases key : specTokenKind marker.kind = .arrow
        case neg =>
          simp [key]
          rfl
        cases isAsync <;> cases (specToken marker).precedingLineBreak <;> simp [key]
        all_goals
          first
          | rfl
          | refine ⟨_, rfl, ?_, seen, input, hs⟩
            simp [Initial.Derivation.append, Lead.tokens, tokens]

end seedbed_typescript.parser.driver.arrow_read
