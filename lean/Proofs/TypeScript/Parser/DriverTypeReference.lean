import Proofs.TypeScript.Parser.DriverTypeAttached
import Proofs.TypeScript.Parser.FullEntity
import Spec.TypeScript.Full.ReadEntityCursor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_reference

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_reference ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_type_reference _ rfl, Full.typeReferenceReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  step with entity.read_entity_name_spec src s q ctx hm hc h h32 as ⟨r, t, answer⟩
  obtain ⟨ext, post⟩ := answer
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨id, pos⟩ := pair
    obtain ⟨subjectNode, stop, tr, hit, ⟨rfl, _, span, means⟩, seen⟩ := post
    have bounds := Full.Read.entity_cursor hit
    rw [span] at bounds
    let head : Head := ⟨s.log.live, {q with pos}, id.span.start, id.id, false⟩
    let first := { tr with marks :=
      ⟨.type_reference, "entity", q.pos.val, pos.val⟩ :: tr.marks }
    have ready : Ready src s t head ctx subjectNode first :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, bounds, means, seen⟩
    simp only [hit, span]
    exact ready.tail_spec

end seedbed_typescript.parser.driver.type_reference
