import Proofs.TypeScript.Parser.DriverTypeMemberBody
import Proofs.TypeScript.Parser.FullModifierList
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.ModifierGroupBounds
import Spec.TypeScript.Full.ModifierGroupRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_member

open Spec.TypeScript

private theorem modifiers_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (same : t.log.entries = s.log.entries) :
    modifiers src t q ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.memberWithModifiers ctx
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val) q.pos.val))
      next u ⦄ := by
  have saved : t.log.live = s.log.live := by
    apply UScalar.eq_of_val_eq
    rw [← trace.Trace.entries_length ext.2.1, ← trace.Trace.entries_length h, same]
  have mode := hm.trans (congrArg specMode ext.1.symm)
  simp only [modifiers, trace.Trace.checkpoint, Std.bind_ok, Full.memberWithModifiers]
  apply WP.spec_bind (modifier_list.read_modifier_list_spec src t q ctx mode hc ext.2.1 h32)
  rintro ⟨r, u⟩ result
  rw [← Full.incremental_modifier_list (extra := Full.driverRules) q.depth.val] at result
  obtain ⟨more, reply⟩ := result
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [reply.2, Initial.markReply, Initial.optReply, Full.import_bind_hit]
      let p : Plan := ⟨src, s, q, ⟨t.log.live, none, q.pos⟩, ctx, none, {}, hm, hc, h, h32, ih,
        by intro v bad; cases bad⟩
      have ready : p.Ready u := ⟨grow, ⟨saved, rfl, by intro v bad; cases bad⟩,
        by simp [p, reply.1, same]⟩
      apply WP.spec_bind (p.body_spec ready)
      intro k ok
      rw [WP.spec_ok]
      exact ok
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact reply
    all_goals rw [reply]; rfl
  | Ok items =>
    obtain ⟨ms, _, tr, hit, ⟨rfl, decode⟩, tokens⟩ := reply
    obtain ⟨_, _, _, _, hi, first, heads, _, lo⟩ := Full.incremental_modifier_list_bounds hit
    have rel : full.ItemsRel src.spec u items ms items.span.stop.val := ⟨rfl, decode⟩
    rw [hit, Initial.markReply, Initial.optReply, Full.import_bind_hit]
    apply WP.spec_bind (parameter.start_byte_spec rel heads)
    intro start start_eq
    let history : Initial.Derivation := { tr with marks :=
      ⟨.type_member, "modifiers", q.pos.val, items.span.stop.val⟩ :: tr.marks }
    let p : Plan := ⟨src, s, { q with pos := items.span.stop }, ⟨t.log.live, some items, start⟩,
      ctx, some ms, history, hm, hc, h, h32, ih, fun _ _ => hi⟩
    have ready : p.Ready u := by
      refine ⟨grow, ⟨saved, ?_, ?_⟩, ?_⟩
      · change full.resolveOptionalItems _ _ (some items) = some (some ms)
        erw [full.resolveOptionalItems, decode]
        rfl
      · intro v eq
        have eq' : ms = v := Option.some.inj eq
        subst v
        exact ⟨heads.trans (congrArg some start_eq.symm), start_eq.symm ▸ lo.le⟩
      · simp [p, history, tokens, same]
    apply WP.spec_bind (p.body_spec ready)
    intro k ok
    rw [WP.spec_ok]
    exact ok

private theorem keep (src : reader.Input) (t : full.Parser) (q : full.Request) (r : Reply)
    (hne : r ≠ .Err (.Parse .Miss)) : after_signature src t q r = ok (.Done r, t) := by
  cases r with
  | Ok => rfl
  | Err err =>
    cases err with
    | Pending => rfl
    | Parse e => cases e <;> first | rfl | exact False.elim (hne rfl)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let k ← start q; ok (k, s)) ⦃ k t => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_member ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_type_member (extra := Full.driverRules) q.depth.val rfl,
    Full.readTypeMember]
  simp only [start, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .CallSignature) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue src.spec) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .call_signature ctx q.pos.val) at post
  rw [resume, resume_signature]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, same, absent⟩ := post
    rw [after_signature, absent]
    exact modifiers_spec src s t q ctx hm hc h h32 ih ext same
  · rw [keep src t q r miss, WP.spec_ok]
    exact Delivers.done ((post.tagged .type_member "signature" q.pos.val).keep miss _)

end seedbed_typescript.parser.driver.type_member
