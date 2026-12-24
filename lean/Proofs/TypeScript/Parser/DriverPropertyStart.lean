import Proofs.TypeScript.Parser.DriverPropertyShorthand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_property

open Spec.TypeScript
open binding_element (OptionalNode)

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .binding_property ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_binding_property _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .RestBinding) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (NodeValue (specSource src)) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .rest_binding ctx q.pos.val) at answer
  obtain ⟨ext, post⟩ := answer
  have mode := hm.trans (congrArg specMode ext.1.symm)
  cases r with
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := post
    have bounds := rel.2.2.bounds
    have endEq : v.span.stop = p.span.stop.val := congrArg Span.stop rel.2.1
    rw [endEq] at bounds
    simp only [resume, resume_binding, after_rest, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok, hit, rel.1]
    refine call_shorthand src s t { q with pos := p.span.stop } ctx (some p) (some v) tr
      q.pos.val mode hc h h32 ih ext tokens (OptionalNode.some rel) ?_
      ((Initial.run_hit_le hit).trans rel.1.le) (by simp)
    rintro _ eq
    cases eq
    exact bounds
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_binding, after_rest, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, resume_binding, after_rest, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
      case Miss =>
        obtain ⟨tokens, miss⟩ := post
        rw [miss]
        refine call_shorthand src s t q ctx none none {} q.pos.val mode hc h h32 ih ext ?_
          OptionalNode.none ?_ (Nat.le_refl _) (fun _ => tokens)
        · simp [tokens]
        · simp
      case TooLarge =>
        apply Delivers.done
        exact ⟨ext, post⟩
      all_goals
        apply Delivers.done
        exact ⟨ext, by rw [post]; rfl⟩

end seedbed_typescript.parser.driver.binding_property
