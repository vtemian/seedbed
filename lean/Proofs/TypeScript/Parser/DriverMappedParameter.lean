import Proofs.TypeScript.Parser.DriverMappedConstraint
import Proofs.TypeScript.Parser.FullNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_parameter

open Spec.TypeScript

private theorem keyword_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (p : full.Parsed) («name» : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t p «name» p.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    keyword src t q s.log.live p ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.mappedParameterReply (specSource src) ctx q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val .type ctx)
        (.hit «name» p.span.stop.val first))) next u ⦄ := by
  rw [keyword, Full.mappedParameterReply]
  apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok kw =>
    have invalid := type_word.invalid_escape_eq ctx kw
    rw [← hc] at invalid
    simp only [specScan, kind_ne, invalid, Std.bind_ok,
      show (specToken kw).kind = specTokenKind kw.kind by rfl,
      show specTokenKind .KwIn = .kwIn by rfl,
      show (specToken kw).span.stop = kw.span.stop.val by rfl]
    by_cases key : specTokenKind kw.kind = .kwIn
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    by_cases escaped : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_right escaped]
    step with trace.Trace.trace_push_spec t.log kw ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    rw [WP.spec_ok]
    have more := full.Extends.append_log (s := t) hv seen
    exact constraint_spec src s {t with log} q ctx p «name» kw first hm hc h h32 ih
      (ext.trans more) (rel.grow more) hs.symm (by simp [seen, ht])

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .mapped_type_parameter ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_mapped_type_parameter _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (primary.parse_property_identifier_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok p =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    rw [hit, rel.1]
    exact keyword_spec src s t q ctx p v tr (hm.trans (congrArg specMode ext.1.symm))
      hc h h32 ih ext ⟨rfl, rel.2⟩ tokens

end seedbed_typescript.parser.driver.mapped_parameter
