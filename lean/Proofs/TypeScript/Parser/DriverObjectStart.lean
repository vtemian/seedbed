import Proofs.TypeScript.Parser.DriverObjectTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_binding

open Spec.TypeScript
open list (Head)

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .object_binding_pattern ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_object_binding_pattern _ rfl, Full.objectBindingReply]
  unfold start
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
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases hl : specTokenKind left.kind = .leftBrace
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := s) hv ht
    let t := { s with log }
    let head : Head := ⟨s.log.live, left.span.start, q.depth, q.context,
      ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have valid := Head.Valid.initial (specSource src) t s.log.live left.span.start q.depth
      q.context left.span.stop bounds.1 bounds.2
    have tail := tail_spec src s t head ctx (Full.emptyArrayItems left.span.stop.val)
      {tokens := [specToken left]} q.depth.val
      ((specSource src).length - left.span.stop.val + 1) h h32 ih hm hc rfl rfl ext valid
      (by simp [t, ht]) (Nat.lt_succ_self _)
    simp only [list.begin_eq, property_eq, Std.bind_ok, WP.spec_ok]
    exact tail.mono fun _ _ result => dispatch.StagePost.tagged result
      .object_binding_pattern "braces" q.pos.val

end seedbed_typescript.parser.driver.object_binding
