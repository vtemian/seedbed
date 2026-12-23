import Proofs.TypeScript.Parser.DriverCommaTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

theorem index_parameters_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    index_parameters src s q ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .index_parameters ctx q.pos.val)) k t ⦄ := by
  rw [Full.run_incremental_index_parameters _ rfl, index_parameters, Full.indexParametersReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok left =>
    have bounds := primary.scanned_bounds (x := left) hs.symm
    simp only [specScan, Std.bind_ok, kind_ne,
      show specTokenKind .LeftBracket = .leftBracket by rfl,
      show (specToken left).kind = specTokenKind left.kind by rfl]
    by_cases hl : specTokenKind left.kind = .leftBracket
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint,
      list.begin_eq, Std.bind_ok]
    step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := s) hv ht
    let t := { s with log }
    let inner := ctx.enter .indexParameters
    let context := {q.context with parameter_outer_await := false}
    have project : context = full.project inner := by simp only [context, hc]; rfl
    let head : Head := ⟨s.log.live, left.span.start, q.depth, context,
      ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have valid := Head.Valid.initial (specSource src) t s.log.live left.span.start q.depth
      context left.span.stop bounds.1 bounds.2
    have tail := tail_spec src s t .Index head inner (Full.emptyArrayItems left.span.stop.val)
      {tokens := [specToken left]} q.depth.val
      ((specSource src).length - left.span.stop.val + 1) h ih ((Initial.Context.enter_mode _ _).trans hm)
      project rfl rfl ext valid
      (by simp [t, ht]) (Nat.lt_succ_self _)
    apply WP.spec_bind tail
    intro k started
    rw [WP.spec_ok]
    exact started.mono fun _ _ result => dispatch.StagePost.tagged result
      .index_parameters "brackets" q.pos.val

end seedbed_typescript.parser.driver.comma
