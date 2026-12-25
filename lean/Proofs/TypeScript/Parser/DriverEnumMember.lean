import Proofs.TypeScript.Parser.DriverEnumValue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.enumeration

open Spec.TypeScript

theorem named_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    named s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .enum_member ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_enum_member _ rfl, Full.enumMemberReply]
  simp only [named, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  refine Delivers.tagged _ _ _ ?_
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .PropertyName) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (dispatch.NodeValue src.spec) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec
      q.depth.val .property_name ctx q.pos.val) at answer
  obtain ⟨ext, post⟩ := answer
  cases r with
  | Err err =>
    simp only [driver.resume, resume_type, resume, after_key, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, first, hit, ⟨p, rfl, rfl, span, resolved⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit]
    simp only [driver.resume, resume_type, resume, after_key, Std.bind_ok, WP.spec_ok]
    let child : full.Request :=
      ⟨p.span.stop, q.depth, {q.context with allow_in := true}⟩
    have hc' : child.context = full.project (ctx.enter .allowIn) := by
      simp only [child, hc]
      rfl
    have hm' := (Initial.Context.enter_mode ctx .allowIn).trans
      (hm.trans (congrArg specMode ext.1.symm))
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t child (.Node .Initializer) (ctx.enter .allowIn) rfl hm' hc' ext.2.1)
    intro reply u result
    simp only [driver.resume, resume_type, resume]
    exact after_value_spec (key := ⟨s.log.live, q.context, p⟩) (d := q.depth.val)
      first u reply hc h h32 rfl ext ⟨rfl, span, resolved⟩ seen result

end seedbed_typescript.parser.driver.enumeration
