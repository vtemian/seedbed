import Proofs.TypeScript.Parser.DriverCommaStart
import Proofs.TypeScript.Parser.DriverProbeTail
import Spec.TypeScript.Full.ProbeParameterListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .parameter_list ctx q.pos.val)) k t ⦄ := by
  have flag : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  rw [start, flag]
  cases probe : ctx.flags.typeProbe
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact comma.parameters_spec src s q ctx hm hc h ih probe
  simp only [↓reduceIte]
  rw [Full.run_incremental_parameter_list_probe
    (extra := Full.driverRules) q.depth.val rfl probe, Full.probeParameterListReply]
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
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hl : specTokenKind left.kind = .leftParen
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint,
      list.begin_eq, Std.bind_ok]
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
      {tokens := [specToken left]} h h32 ih hm hc probe rfl ext valid (by simp [t, ht])
    apply WP.spec_mono tail
    rintro ⟨k, u⟩ started
    exact started.mono fun _ _ result => dispatch.StagePost.tagged result
      .parameter_list "parameters" q.pos.val

end seedbed_typescript.parser.driver.parameter_probe
