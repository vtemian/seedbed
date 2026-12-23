import Proofs.TypeScript.Parser.DriverMappedAhead
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.FullSigned
import Spec.TypeScript.Full.MappedTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped

open Spec.TypeScript

private theorem binder_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    binder src t q s.log.live ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.mappedBinderReply (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
        ctx q.pos.val first)) next u ⦄ := by
  unfold binder Full.mappedBinderReply
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBracket = .leftBracket by rfl]
    by_cases hk : specTokenKind x.kind = .leftBracket
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    simp only [WP.spec_ok]
    let u := { t with log }
    have grow : full.Extends s u := ext.trans (full.Extends.append_log hv seen)
    exact Delivers.cut (first.append { tokens := [specToken x] }) h grow
      (by simp [u, seen, ht, Initial.Derivation.append])
      (ih u { q with pos := x.span.stop } (.Node .MappedTypeParameter) ctx rfl hm hc hv)

private theorem front_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ [left]) :
    front src t { q with pos := left.span.stop } s.log.live ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Full.mappedFrontReply (specSource src)
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
          ctx (specToken left) (Initial.run Full.grammar (specSource src) q.depth.val
            .readonly_modifier ctx left.span.stop.val))) next u ⦄ := by
  unfold front
  apply WP.spec_bind (signed.parse_readonly_modifier_spec src t { q with pos := left.span.stop }
    ctx hm hc ext.2.1 h32)
  rintro ⟨r, u⟩ ⟨more, post⟩
  dsimp only at post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2]
      exact binder_spec src s u { q with pos := left.span.stop } ctx { tokens := [specToken left] }
        mode hc h ih grow (by simp [post.1, ht])
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨_, pos⟩ := pair
    obtain ⟨_, _, tr, hit, ⟨rfl, _⟩, seen⟩ := post
    rw [hit]
    exact binder_spec src s u { q with pos } ctx ⟨specToken left :: tr.tokens, tr.marks⟩
      mode hc h ih grow (by simp [seen, ht])

private theorem start_body_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) :
    start_body src s q left ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.mappedFrontReply (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)
        ctx (specToken left) (Initial.run Full.grammar (specSource src) q.depth.val
          .readonly_modifier ctx left.span.stop.val))) next t ⦄ := by
  simp only [start_body, trace.Trace.checkpoint, Std.bind_ok]
  step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  exact front_spec src s { s with log } q ctx left hm hc h h32 ih
    (full.Extends.append_log hv seen) seen

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .mapped_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_mapped_type _ rfl rfl, Full.mappedTypeReply]
  unfold start
  apply WP.spec_bind (opening_spec src s.mode q ctx hm hc)
  intro left he
  rw [← he]
  cases left with
  | none =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | some x => exact start_body_spec src s q ctx x hm hc h h32 ih

end seedbed_typescript.parser.driver.mapped
