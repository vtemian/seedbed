import Proofs.TypeScript.Parser.DriverUnaryRest
import Proofs.TypeScript.Parser.DriverAwait
import Proofs.TypeScript.Parser.DriverUpdate
import Spec.TypeScript.Full.UnaryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private def unaryOp (k : TokenKind) : Bool :=
  if k = .plus then true
  else if k = .minus then true
  else if k = .tilde then true
  else if k = .bang then true
  else if k = .kwDelete then true
  else if k = .kwTypeof then true
  else if k = .kwVoid then true
  else false

private theorem unary_op_eq (k : token.TokenKind) : unary_op k = ok (unaryOp (specTokenKind k)) := by
  cases k <;> rfl

private theorem entry_eq (entry : full.JsxEntry) :
    (match entry with
      | .Expression => ok (full.JsxEntry.Expression, false)
      | .Unary => ok (full.JsxEntry.Unary, true)
      | .Attribute => ok (full.JsxEntry.Attribute, false)
      | .Child => ok (full.JsxEntry.Child, false)) =
      ok (entry, match entry with | .Unary => true | _ => false) := by
  cases entry <;> rfl

private theorem start_eq (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (t : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (eq : scanner.scan src q.pos .Normal s.mode = ok (.Ok t)) :
    start src s q =
      if unaryOp (specTokenKind t.kind) then operand s q t
      else ok (.Call (.Node .AwaitExpression) q
        (.Retry q (.UnaryAssertion (Full.unaryIsJsx ctx (specToken t)))), s) := by
  have entry : (match q.context.jsx_entry with | .Unary => true | _ => false) =
      (ctx.flags.jsxEntry == .unary) := by
    rw [hc, full.project]
    cases ctx.flags.jsxEntry <;> rfl
  simp only [start, eq, unary_op_eq, Std.bind_ok, mode_eq, entry_eq, kind_eq,
    decide_eq_true_eq, ← hm, entry, Full.unaryIsJsx,
    show (specToken t).kind = specTokenKind t.kind by rfl, show specTokenKind .Less = .less by rfl]
  by_cases a : ctx.mode = .tsx <;> by_cases b : ctx.flags.jsxEntry = .unary <;>
    by_cases c : specTokenKind t.kind = .less <;> simp [a, b, c]

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .unary_expression ctx q.pos.val)) next u ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src q.pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  rw [Full.run_incremental_unary_expression _ rfl rfl rfl, Full.unaryReply, ← hs]
  cases item with
  | Err =>
    simp only [start, eq, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok t =>
    rw [start_eq src s q ctx t hm hc eq, operand_eq s q t hc]
    simp only [specScan, unaryOp, Full.unaryDispatch,
      show (specToken t).kind = specTokenKind t.kind by rfl]
    by_cases key : specTokenKind t.kind = .plus
    · simp only [ite_eq_left key, ↓reduceIte]
      exact symbol_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "plus" .plus (by decide) hm hc h h32 ih
        hs.symm rfl rfl rfl key
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .minus
    · simp only [ite_eq_left key, ↓reduceIte]
      exact symbol_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "minus" .minus (by decide) hm hc h h32 ih
        hs.symm rfl rfl rfl key
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .tilde
    · simp only [ite_eq_left key, ↓reduceIte]
      exact symbol_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "tilde" .tilde (by decide) hm hc h h32 ih
        hs.symm rfl rfl rfl key
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .bang
    · simp only [ite_eq_left key, ↓reduceIte]
      exact symbol_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "not" .bang (by decide) hm hc h h32 ih
        hs.symm rfl rfl rfl key
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .kwDelete
    · simp only [ite_eq_left key, ↓reduceIte]
      exact begin_prefix_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "delete" .deleteExpression (fun n => .child n .nil) hm hc h h32 ih
        hs.symm rfl rfl rfl (PrefixProjects.deleteExpression key)
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .kwTypeof
    · simp only [ite_eq_left key, ↓reduceIte]
      exact begin_prefix_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "typeof" .typeOfExpression (fun n => .child n .nil) hm hc h h32 ih
        hs.symm rfl rfl rfl (PrefixProjects.typeOfExpression key)
    simp only [ite_eq_right key]
    by_cases key : specTokenKind t.kind = .kwVoid
    · simp only [ite_eq_left key, ↓reduceIte]
      exact begin_prefix_spec src s q ctx t .UnaryExpression (ctx.enter (.jsx .unary))
        .unary_expression "void" .voidExpression (fun n => .child n .nil) hm hc h h32 ih
        hs.symm rfl rfl rfl (PrefixProjects.voidExpression key)
    simp only [ite_eq_right key]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact rest_spec src s q ctx (specToken t) hm hc h ih

end seedbed_typescript.parser.driver.unary
