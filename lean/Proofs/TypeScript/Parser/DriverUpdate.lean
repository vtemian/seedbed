import Proofs.TypeScript.Parser.DriverUpdatePostfix
import Proofs.TypeScript.Parser.DriverUpdatePrefix
import Spec.TypeScript.Full.UpdateRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private theorem property_eq (k : token.TokenKind) :
    name_role.NameRole.Property.accepts k =
      ok (Initial.NameRole.property.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Property k)
  exact eq

private theorem greater_eq (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Greater =
      ok (specTokenKind k == .greater) := by
  rw [kind_eq]
  apply congrArg (fun b : Bool => ok b)
  apply Bool.eq_iff_iff.mpr
  simp [show specTokenKind .Greater = .greater by rfl]

private theorem jsx_ahead_eq (src : Slice U8) (mode : token.Mode) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode mode) :
    jsx_ahead src mode pos = ok (Full.updateJsxAhead (specSource src) ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  simp only [jsx_ahead, eq, Std.bind_ok, Full.updateJsxAhead, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, property_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases Initial.NameRole.property.accepts (specTokenKind x.kind) with
    | true => rfl
    | false =>
      obtain ⟨right, er, hr⟩ := file.result_of_spec (scanner.scan_correct src pos .JsxTag mode)
      simp only [specGoal, ← hm] at hr
      simp only [Bool.false_eq_true, ↓reduceIte, er, Std.bind_ok, ← hr]
      cases right with
      | Err => rfl
      | Ok t => exact greater_eq t.kind

theorem mode_eq (mode : token.Mode) :
    (match mode with
      | .Ts => ok (token.Mode.Ts, false)
      | .Tsx => ok (token.Mode.Tsx, true)) =
      ok (mode, decide (specMode mode = .tsx)) := by
  cases mode <;> rfl

private theorem update_eq (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (t : token.Token) (hm : ctx.mode = specMode s.mode)
    (eq : scanner.scan src q.pos .Normal s.mode = ok (.Ok t)) :
    unary.update src s q =
      match Full.updateOp (specTokenKind t.kind) with
      | some _ => begin_prefix s q t .LeftHandSide q.context
      | none =>
        if ctx.mode = .tsx ∧ specTokenKind t.kind = .less ∧
            Full.updateJsxAhead (specSource src) ctx t.span.stop.val = true then
          do let next ← fallback q true; ok (next, s)
        else ok (.Call (.Node .LeftHandSide) q (.UpdateOperand q.context), s) := by
  simp only [unary.update, eq, update_op_eq, Std.bind_ok]
  cases Full.updateOp (specTokenKind t.kind) with
  | some => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mode_eq, kind_eq, Std.bind_ok,
      decide_eq_true_eq, show specTokenKind .Less = .less by rfl,
      jsx_ahead_eq src s.mode ctx t.span.stop hm, ← hm]
    by_cases jsx : ctx.mode = .tsx <;> by_cases less : specTokenKind t.kind = .less <;>
      simp [jsx, less]

private theorem jsx_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let next ← fallback q true; ok (next, s)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .jsx_fragment (ctx.enter (.jsx .expression)) q.pos.val)) next u ⦄ := by
  let child := { q with context := full.project (ctx.enter (.jsx .expression)) }
  simp only [fallback, hc, ↓reduceIte, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s child (.Node .JsxFragment) (ctx.enter (.jsx .expression)) rfl hm rfl h)
  intro r out post
  rw [resume, WP.spec_ok]
  exact Delivers.done post

theorem update_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    unary.update src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
        .update_expression ctx q.pos.val)) next u ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src q.pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  rw [Full.run_incremental_update_expression _ rfl rfl, Full.updateReply, ← hs]
  cases item with
  | Err =>
    simp only [unary.update, eq, Std.bind_ok, failed, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok t =>
    rw [update_eq src s q ctx t hm eq]
    simp only [specScan, show (specToken t).kind = specTokenKind t.kind by rfl,
      show (specToken t).span.stop = t.span.stop.val by rfl]
    cases hop : Full.updateOp (specTokenKind t.kind) with
    | some op =>
      rw [hc]
      exact symbol_spec src s q ctx t .LeftHandSide ctx .update_expression op.preLabel
        op.kind op.prefixKind hm hc h h32 ih hs.symm rfl rfl rfl (Full.updateOp_kind hop)
    | none =>
      dsimp only
      split
      · exact jsx_spec src s q ctx hm hc h ih
      · rw [WP.spec_ok]
        exact update_operand_spec src s q ctx hm hc h h32 ih

end seedbed_typescript.parser.driver.unary
