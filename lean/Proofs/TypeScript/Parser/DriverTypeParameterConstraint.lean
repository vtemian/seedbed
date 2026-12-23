import Proofs.TypeScript.Parser.DriverTypeAhead
import Proofs.TypeScript.Parser.DriverTypeParameterOperand
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

theorem constraint_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (front : Full.TypeParamLead) (first : Initial.Derivation)
    (keyword : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src head.q.depth.val) (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (valid : type_parameter_name.Valid (specSource src) t head.lead front head.lead.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hs : Initial.scan (specSource src) head.lead.stop.val .normal ctx.mode = .ok (specToken keyword)) :
    constraint src t head keyword ⦃ next u => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.typeParamConstraint (specSource src)
        ctx front head.lead.stop.val head.q.depth.val (specToken keyword)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) head.q.depth.val
          .unary_expression ctx)))) next u ⦄ := by
  simp only [constraint, Full.typeParamConstraint, hc, type_word.invalid_escape_eq, Std.bind_ok,
    show (specToken keyword).span.stop = keyword.span.stop.val by rfl]
  by_cases escaped : (!ctx.flags.typeProbe &&
      ((specToken keyword).flags.fixed || (specToken keyword).flags.braced)) = true
  · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  simp only [ite_eq_right escaped]
  apply WP.spec_bind (type_ahead.constraint_route_spec src t.mode ctx keyword.span.stop hm
    (Initial.scan_valid hs).1.1.bounds.2)
  intro route select
  rw [← select]
  cases route with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok choice =>
    cases choice with
    | none =>
      simp only [saved, specLex, Option.map, Initial.prependReply]
      exact typed_spec h ext
    | some look =>
      have pick : Full.constraintRoute (specSource src) ctx keyword.span.stop.val =
          .ok (some (specToken look)) := select.symm
      have seen := (Full.constraintRoute_some pick).1
      simp only [specLex, Option.map]
      step with trace.Trace.trace_push_spec t.log keyword ext.2.1 as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, pushed⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
      simp only [WP.spec_ok]
      have more := full.Extends.append_log (s := t) hv pushed
      have child := call_operand src s { t with log } head ctx front first keyword look hm hc h h32 ih
        (ext.trans more) saved (valid.grow more.2.2.1) (by simp [pushed, ht]) hs seen
      simp only [hc] at child
      exact child

end seedbed_typescript.parser.driver.type_parameter
