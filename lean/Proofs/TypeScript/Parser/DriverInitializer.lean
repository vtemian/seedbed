import Proofs.TypeScript.Parser.DriverTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem resume_initializer {src : Slice U8} {s t u : full.Parser} {depth pos : Nat}
    {equal : token.Token} {a : Initial.Reply Full.Node} {r : Reply}
    (h : s.log.Valid) (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens ++ [equal])
    (committed : a ≠ .fail .miss)
    (hp : dispatch.StagePost (dispatch.ValueRel (specSource src)) t r u a) :
    resume u (.Initializer s.log.live) r ⦃ next v => Delivers src depth (fun reply out =>
      dispatch.StagePost (dispatch.ValueRel (specSource src)) s reply out
        (Full.initializerFinish pos (specToken equal) a)) next v ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  unfold resume
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [Std.bind_ok, ↓reduceIte]
      step with trace.Trace.rollback h grow.2.1 grow.2.2.2 as ⟨log, valid, _, tokens⟩
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [post.2]; rfl⟩
    | Parse e =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case Miss => exact False.elim (committed post.2)
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok p =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    apply Delivers.done
    obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := post
    exact ⟨grow, v, stop, ⟨specToken equal :: tr.tokens,
      ⟨.initializer, "equal", pos, stop⟩ :: tr.marks⟩, rfl, rel, by simp [tokens, ht]⟩

theorem initializer_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    initializer src s q ⦃ next t => Delivers src (q.depth.val + 1) (fun r out =>
      dispatch.StagePost (dispatch.ValueRel (specSource src)) s r out
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .initializer ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_initializer _ rfl rfl rfl, Full.initializerReply]
  unfold initializer
  step as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok equal =>
    have bounds := primary.scanned_bounds (x := equal) hi.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken equal).kind = specTokenKind equal.kind by rfl,
      show specTokenKind .Equal = .equal by rfl,
      show (specToken equal).span.stop = equal.span.stop.val by rfl]
    by_cases hk : specTokenKind equal.kind = .equal
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step as ⟨saved, eq⟩
    subst saved
    step with trace.Trace.trace_push_spec s.log equal h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    let child := { q with pos := equal.span.stop }
    let t := { s with log }
    have ext := full.Extends.append_log (s := s) hv ht
    have mode : (ctx.enter .freshAssignment).mode = specMode t.mode :=
      (Initial.Context.enter_mode _ _).trans hm
    have context : child.context = full.project (ctx.enter .freshAssignment) := hc
    refine initializer_target_spec src s t child (ctx.enter .freshAssignment) q.pos.val equal
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .assignment_expression (ctx.enter .freshAssignment) equal.span.stop.val)
      mode context h32 ext ht bounds.2 ?_
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t child (.Node .AssignmentExpression) _ rfl mode context hv)
    intro v u post
    exact resume_initializer h ext ht
      (Full.incremental_assignment_committed (extra := Full.driverRules) rfl rfl) post

end seedbed_typescript.parser.driver
