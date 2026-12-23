import Proofs.TypeScript.Parser.DriverNamedQuestion
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_signature

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let k ← start s q; ok (k, s)) ⦃ k t => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .named_signature ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_named_signature (extra := Full.driverRules) q.depth.val rfl,
    Full.namedSignatureReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .PropertyName) ctx rfl hm hc h)
  intro r t child
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .property_name ctx q.pos.val) at child
  obtain ⟨ext, post⟩ := child
  simp only [driver.resume, resume_signature, resume]
  cases r with
  | Err err =>
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case TooLarge => exact post
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨key, _, tr, hit, ⟨item, rfl, rfl, span, means⟩, tokens⟩ := post
    have bounds := means.bounds.1
    rw [span] at bounds
    let first : Initial.Derivation := { tr with marks :=
      ⟨.named_signature, "name", q.pos.val, item.span.stop.val⟩ :: tr.marks }
    let head : Head := ⟨{ q with pos := item.span.stop }, s.log.live, item, none⟩
    have ready : Ready src s t head ctx key none first :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext,
        ⟨rfl, span, means⟩, rfl, bounds, tokens⟩
    rw [hit, Initial.markReply, Full.import_bind_hit]
    exact question_spec ready

end seedbed_typescript.parser.driver.named_signature
