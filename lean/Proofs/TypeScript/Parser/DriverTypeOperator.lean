import Proofs.TypeScript.Parser.DriverTypeOperatorOperand
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_operator

open Spec.TypeScript

private theorem select_eq (k : token.TokenKind) :
    select k ⦃ r => r.map full.TypeOperator.decode = Full.typePrefixOp (specTokenKind k) ⦄ := by
  simp only [select, kind_eq, Std.bind_ok, decide_eq_true_eq, Full.typePrefixOp,
    show specTokenKind .KwKeyof = .kwKeyof by rfl,
    show specTokenKind .KwUnique = .kwUnique by rfl,
    show specTokenKind .KwReadonly = .kwReadonly by rfl]
  by_cases keyof : specTokenKind k = .kwKeyof
  · simp only [ite_eq_left keyof, WP.spec_ok]; rfl
  by_cases unique : specTokenKind k = .kwUnique
  · simp only [ite_eq_right keyof, ite_eq_left unique, WP.spec_ok]; rfl
  by_cases readonly : specTokenKind k = .kwReadonly <;>
    simp [keyof, unique, readonly, full.TypeOperator.decode, WP.spec_ok]

private theorem postfix_eq (q : full.Request) (ctx : Initial.Context)
    (hc : q.context = full.project ctx) :
    retry q .TypePostfix = ok (.Call (.Node .PostfixType)
      { q with context := full.project (ctx.enter .conditionalArm) } .Forward) := by
  change «postfix» q = _
  simp only [«postfix», hc]
  rfl

private theorem base_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (Full.typeOperatorBase ctx q.pos.val
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)))
      (.Call (.Node .InferType) q (.Retry q .TypePostfix)) s := by
  rw [Full.typeOperatorBase]
  refine Delivers.choice (ih.cursorNode (q := q) .InferType rfl hm hc h) ?_
  intro t ext _
  have mode : (ctx.enter .conditionalArm).mode = specMode t.mode :=
    (Initial.Context.enter_mode _ _).trans (hm.trans (congrArg specMode ext.1.symm))
  rw [postfix_eq q ctx hc, WP.spec_ok]
  exact Delivers.forward (ih t { q with context := full.project (ctx.enter .conditionalArm) }
    (.Node .PostfixType) (ctx.enter .conditionalArm) rfl mode rfl ext.2.1)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_operator ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_type_operator _ rfl, Full.typeOperatorReply, start]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, show (specToken x).kind = specTokenKind x.kind by rfl]
    apply WP.spec_bind (select_eq x.kind)
    intro selected eq
    rw [← eq]
    cases selected with
    | none =>
      erw [WP.spec_ok]
      exact base_spec src s q ctx hm hc h ih
    | some op =>
      have test := type_word.invalid_escape_eq ctx x
      rw [← hc] at test
      simp only [Full.typePrefixReply, Option.map, test, Std.bind_ok,
        show (specToken x).span.stop = x.span.stop.val by rfl]
      by_cases escaped : (!ctx.flags.typeProbe &&
          ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
      · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right escaped, trace.Trace.checkpoint, Std.bind_ok]
      step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      have lower := (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds.1
      have ready : Prefix src s { s with log } q ctx x :=
        ⟨hm, hc, h, h32, ih, full.Extends.append_log hv ht, ht, lower, bounds⟩
      exact ready.operand_spec op

end seedbed_typescript.parser.driver.type_operator
