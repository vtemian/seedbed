import Proofs.TypeScript.Parser.DriverArrowPeek
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_read

open Spec.TypeScript

theorem names_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync : Bool) (hm : ctx.mode = specMode mode)
    (hc : q.context = full.project ctx) :
    names src mode q isAsync ⦃ r => NamesPost (specSource src) ctx q.pos q.depth.val isAsync r
      (Full.simpleArrowRead (specSource src) ctx q.pos.val q.depth.val isAsync) ⦄ := by
  obtain ⟨item, eq, hs⟩ := peek_eq src mode q.pos ctx hm
  rw [names, eq, Std.bind_ok]
  cases item with
  | Err e =>
    simp [peekResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Full.simpleArrowRead, hs, specScan]
    rfl
  | Ok first =>
    simp only [specScan] at hs
    simp only [peekResult, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases isAsync
    case false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact names_hit (before := {}) hs (by intro kw eq; cases eq) hs rfl rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    next =>
      rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac, Full.simpleArrowRead, hs]
      rfl
    next =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
      have start : (specToken first).kind = specTokenKind first.kind := rfl
      have stop : (specToken first).span.stop = first.span.stop.val := rfl
      simp only [hd, kind_ne, show specTokenKind .KwAsync = .kwAsync by rfl, hc,
        type_word.invalid_escape_eq ctx first, Std.bind_ok]
      by_cases key : specTokenKind first.kind = .kwAsync
      case neg =>
        simp only [ite_eq_right key, ↓reduceIte, Std.bind_ok, WP.spec_ok,
          Full.simpleArrowRead, hs, Full.arrowModifiersReply, Full.run_async_arrow_head,
          Full.asyncArrowHeadReply, start]
        rfl
      simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      cases bad : (!ctx.flags.typeProbe &&
        ((specToken first).flags.fixed || (specToken first).flags.braced))
      case true =>
        simp only [↓reduceIte, WP.spec_ok, Full.simpleArrowRead, hs, Full.arrowModifiersReply,
          Full.run_async_arrow_head, Full.asyncArrowHeadReply, start, ite_eq_left key, bad]
        rfl
      obtain ⟨next, eqNext, hn⟩ := peek_eq src mode first.span.stop ctx hm
      simp only [Bool.false_eq_true, ↓reduceIte, eqNext, Std.bind_ok]
      cases next with
      | Err e =>
        simp only [Full.simpleArrowRead, hs, Full.arrowModifiersReply, ↓reduceIte,
          Full.run_async_arrow_head, Full.asyncArrowHeadReply, start, ite_eq_left key, bad,
          Bool.false_eq_true, stop, hn, specScan]
        simp [peekResult, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        rfl
      | Ok param =>
        simp only [specScan] at hn
        simp only [peekResult, core.result.Result.Insts.CoreOpsTry.branch,
          yield_expression.preceding_line_break_eq, Std.bind_ok]
        cases line : (specToken param).precedingLineBreak
        case true =>
          simp only [↓reduceIte, WP.spec_ok, Full.simpleArrowRead, hs, Full.arrowModifiersReply,
            Full.run_async_arrow_head, Full.asyncArrowHeadReply, start, ite_eq_left key, bad,
            Bool.false_eq_true, stop, hn, line]
          rfl
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine names_hit (before := ⟨[specToken first],
          [⟨.async_arrow_head, "async", q.pos.val, first.span.stop.val⟩]⟩) hs ?_ hn ?_ rfl
        · intro kw same
          cases same
          exact hs
        · simp only [Full.arrowModifiersReply, ↓reduceIte, Full.run_async_arrow_head,
            Full.asyncArrowHeadReply, hs, start, ite_eq_left key, bad, Bool.false_eq_true,
            stop, hn, line]
          rfl

end seedbed_typescript.parser.driver.arrow_read
