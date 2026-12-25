import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverCursorCut
import Proofs.TypeScript.Parser.DriverTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem resume_initializer {src : reader.Input} [src.Fresh] {s t u : full.Parser} {depth pos : Nat}
    {ctx : Initial.Context} {equal : token.Token} {a : Initial.Reply Full.Node} {r : Reply}
    (h : s.log.Valid) (ext : full.Extends s t) (ht : t.log.entries = s.log.entries ++ [trace.blank equal])
    (hm : ctx.mode = specMode t.mode)
    (hp : dispatch.StagePost (dispatch.CursorValue src.spec pos) t r u a) :
    resume src u (.InitializerValue s.log.live equal.span.stop) r ⦃ next v =>
      Delivers src depth (cursorPost src pos s (Full.initializerFinish pos (specToken equal)
        (Full.recoverExpression src.spec ctx equal.span.stop.val a))) next v ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, initializer_value]
      exact cursor_pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, initializer_value, WP.spec_ok]
      case Miss =>
        rw [post.2, Full.recoverExpression_miss, Full.initializerFinish_missing]
        apply WP.spec_bind (missing_expression_spec src s u ctx equal.span.stop
          (by rw [more.1, hm]) grow (depth := depth))
        intro next done
        rw [WP.spec_ok]
        exact done.cursor _
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok p =>
    simp only [resume, initializer_value, WP.spec_ok]
    apply Delivers.done
    obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := post
    exact ⟨grow, v, stop, ⟨specToken equal :: tr.tokens,
      ⟨.initializer, "equal", pos, stop⟩ :: tr.marks⟩, rfl, rel, by simp [tokens, ht]⟩

theorem initializer_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    initializer src s q ⦃ next t => Delivers src (q.depth.val + 1) (fun r out =>
      dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r out
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .initializer ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_initializer_recover _ rfl, Full.initializerReply]
  unfold initializer
  step with reader.scan_doc_spec src q.pos .Normal s.mode as ⟨item, hi⟩
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok equal =>
    have bounds := reader.scanned_bounds (x := equal) hi.symm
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
    step with trace.Trace.push_entries s.log equal h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [full.Request.fresh_assignment_eq, Std.bind_ok]
    let child := q.freshAt equal.span.stop
    let t := { s with log }
    have ext := full.Extends.append_log (s := s) hv ht
    have mode : (ctx.enter .freshAssignment).mode = specMode t.mode :=
      (Initial.Context.enter_mode _ _).trans hm
    have context : child.context = full.project (ctx.enter .freshAssignment) :=
      q.freshAt_project equal.span.stop hc
    refine initializer_target_spec src s t child (ctx.enter .freshAssignment) q.pos.val equal
      (Full.recoverExpression src.spec (ctx.enter .freshAssignment) equal.span.stop.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .assignment_expression (ctx.enter .freshAssignment) equal.span.stop.val))
      mode context h32 ext ht bounds.2 ?_
    apply Delivers.call (Nat.lt_succ_self _)
      (ih.cursorNode (q := child) .AssignmentExpression rfl mode context hv)
    intro v u post
    exact resume_initializer h ext ht mode (dispatch.StagePost.weaken_cursor
      (reader.scan_valid (t := specToken equal) hi.symm).1.1.bounds.1 post)

end seedbed_typescript.parser.driver
