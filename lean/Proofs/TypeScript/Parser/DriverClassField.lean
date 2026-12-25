import Proofs.TypeScript.Parser.DriverClassFieldFinish
import Proofs.TypeScript.Parser.DriverObjectMarks
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_field

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .property_declaration ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_property_declaration _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  rw [Full.fieldReply]
  refine Delivers.tagged _ _ _ ?_
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .PropertyName) ctx rfl hm hc h)
  intro r t post
  change dispatch.StagePost (NodeValue src.spec) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec
      q.depth.val .property_name ctx q.pos.val) at post
  obtain ⟨ext, reply⟩ := post
  cases r with
  | Err err =>
    simp only [resume, resume_class, after_name, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have rel : full.NodeRel src.spec t p v p.span.stop.val := ⟨rfl, span, means⟩
    have limits := means.bounds
    rw [span] at limits
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have answer : Full.objectQuestion src.spec ctx p.span.stop.val =
        object_marks.nextMarker src.spec ctx p.span.stop.val .Question true := by
      unfold Full.objectQuestion object_marks.nextMarker
      cases Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p.span.stop.val .normal with
      | error => rfl
      | ok x => simp [show specTokenKind .Question = .question by rfl]
    rw [hit, Full.import_bind_hit, Full.fieldAfterName, answer, resume, resume_class, after_name]
    apply WP.spec_bind (object_marks.marker_spec src t p.span.stop .Question true ctx mode ext.2.1
      limits.2)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := ext.trans more
    cases r with
    | Err e =>
      obtain ⟨ne, failedMark⟩ := post
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
      case Miss => contradiction
      case TooLarge => exact ⟨grow, failedMark⟩
      all_goals exact ⟨grow, by rw [failedMark]; rfl⟩
    | Ok pair =>
      obtain ⟨question, pos⟩ := pair
      obtain ⟨marks, ok, lo, hi, seen⟩ := post
      rw [ok, Full.import_bind_hit, Full.prependReply_append]
      let head : Head := ⟨s.log.live, { q with pos }, p, question, none, none⟩
      have ready : Ready src s u head ctx v none none (tr.append marks) :=
        ⟨mode.trans (congrArg specMode more.1.symm), hc, h, h32, ih, rfl, grow, rel.grow more,
          rfl, rfl, limits.1.trans lo, hi, groups.recorded_append tokens seen⟩
      dsimp only [head] at ready
      cases question <;> simp only [object_marks.symbol, show specTokenKind .Question = .question by rfl,
        ↓reduceIte, full.objectQuestion, Option.map_none, Option.map_some, Option.isNone_none,
        Option.isNone_some, core.option.Option.is_none, Bool.false_eq_true, field_eq,
        Std.bind_ok] <;> erw [WP.spec_ok]
      · exact ready.bang_spec
      · exact ready.type_spec

end seedbed_typescript.parser.driver.class_field
