import Proofs.TypeScript.Parser.DriverConditionalTypeBody
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

private theorem keep_check {src : Slice U8} {s t : full.Parser} {check : full.Parsed}
    {a : Full.Node} {first : Initial.Derivation} {d : Nat} (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t check a check.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src d (nodePost src s (Initial.prependReply first (.hit a check.span.stop.val {})))
      (.Done (.Ok (.Node check))) t := by
  apply Delivers.done
  refine ⟨ext, a, check.span.stop.val, first.append {}, rfl, ⟨check, rfl, rel⟩, ?_⟩
  simp [ht, Initial.Derivation.append]

private theorem after_check_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (check : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t check a check.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    after_check src t s.log.live q (.Ok (.Node check)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.prependReply first (Full.conditionalTypeRest (specSource src) ctx
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
          a check.span.stop.val))) next u ⦄ := by
  have allow : q.context.allow_conditional_type = ctx.flags.allowConditionalType := by
    rw [hc]; rfl
  simp only [after_check, Full.conditionalTypeRest, Full.conditionalExtendsReply, allow]
  cases ctx.flags.allowConditionalType with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact keep_check ext rel ht
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src check.span.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok kw =>
      have bounds := (Initial.scan_valid (t := specToken kw) hs.symm).1.1.bounds
      simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok,
        show (specToken kw).kind = specTokenKind kw.kind by rfl]
      cases (specToken kw).precedingLineBreak with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        exact keep_check ext rel ht
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, kind_ne, Std.bind_ok,
          show specTokenKind .KwExtends = .kwExtends by rfl]
        by_cases key : specTokenKind kw.kind = .kwExtends
        case neg =>
          simp only [ite_eq_right key, ↓reduceIte, WP.spec_ok]
          exact keep_check ext rel ht
        have invalid := type_word.invalid_escape_eq ctx kw
        rw [← hc] at invalid
        simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte,
          invalid, Std.bind_ok]
        by_cases escaped : (!ctx.flags.typeProbe &&
            ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
        · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext, rfl⟩
        simp only [ite_eq_right escaped]
        step with trace.Trace.trace_push_spec t.log kw ext.2.1 as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, pushed⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext,
            Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
        let head : Head := ⟨s.log.live, {q with pos := kw.span.stop}, check⟩
        have more := full.Extends.append_log (s := t) hv pushed
        have lo := rel.2.2.bounds.1
        rw [rel.2.1] at lo
        have ready : Ready src s {t with log} head ctx a first {tokens := [specToken kw]}
            head.q.pos := ⟨hm, hc, h, h32, ih, rfl, ext.trans more, rel.grow more,
          lo.trans bounds.1, bounds.2, by simp [pushed, ht]⟩
        exact body_spec ready

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .conditional_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_conditional_type _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .UnionType) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .union_type ctx q.pos.val) at answer
  obtain ⟨ext, reply⟩ := answer
  cases r with
  | Err err =>
    simp only [driver.resume, resume_type, after_check, Full.conditionalTypeReply, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨a, _, tr, hit, ⟨check, rfl, rfl, span, means⟩, tokens⟩ := reply
    let first := {tr with marks :=
      ⟨.conditional_type, "union", q.pos.val, check.span.stop.val⟩ :: tr.marks}
    rw [driver.resume, resume_type, Full.conditionalTypeReply_hit hit]
    exact after_check_spec src s t q ctx check a first
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext ⟨rfl, span, means⟩ tokens

end seedbed_typescript.parser.driver.conditional_type
