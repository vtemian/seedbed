import Proofs.TypeScript.Parser.DriverUpdatePrefix
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.AwaitRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

theorem operand_eq (s : full.Parser) (q : full.Request) (t : token.Token)
    {ctx : Initial.Context} (hc : q.context = full.project ctx) :
    operand s q t = begin_prefix s q t .UnaryExpression (full.project (ctx.enter (.jsx .unary))) := by
  simp only [operand, hc]
  rfl

private theorem if_accept {α : Type} (a b : Bool) (x y : α) :
    (if a then x else if b then x else y) = (if a || b then x else y) := by
  cases a <;> cases b <;> rfl

theorem await_start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    await_start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .await_expression ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_await_expression _ rfl, Full.awaitReply]
  unfold await_start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok kw =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .ok (specToken kw) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwAwait = .kwAwait by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases key : specTokenKind kw.kind = .kwAwait
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src kw.span.stop .Normal s.mode)
    intro more hn
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases more with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok next =>
      have active : q.context.await_context = ctx.flags.awaitContext := by rw [hc]; rfl
      simp only [specScan, active, yield_expression.same_line_operand_eq, Std.bind_ok, if_accept]
      by_cases accept : (ctx.flags.awaitContext || Full.sameLineOperand (specToken next)) = true
      case neg =>
        simp only [ite_eq_right accept, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left accept, operand_eq s q kw hc]
      exact begin_prefix_spec src s q ctx kw .UnaryExpression (ctx.enter (.jsx .unary))
        .await_expression "operand" .awaitExpression (fun v => .child v .nil) hm hc h h32 ih
        scan rfl rfl rfl (PrefixProjects.awaitExpression key)

end seedbed_typescript.parser.driver.unary
