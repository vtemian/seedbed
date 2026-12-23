import Proofs.TypeScript.Parser.DriverMappedMembers
import Proofs.TypeScript.Parser.FullSigned
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_body

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : mapped.Opening} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {ro : Option Full.Node}
  {key : Key} {param : Full.Node} {«name» markerValue ty : Option Full.Node}
  {body : Body} {tail : Tail}

private theorem annotation_spec (a : Ready src s t body.key.lead ctx pos first ro)
    (paramRel : full.Means (specSource src) t body.key.parameter param)
    (nm : Slot src t body.name «name») (marker : Slot src t body.question markerValue) :
    (do let next ← annotation body pos; ok (next, t)) ⦃ next u =>
      Goal src s body.key.lead first
        ((input src body.key.lead ctx).annotation body.key.lead.left.start.val ro param «name»
          markerValue pos.val) next u ⦄ := by
  simp only [annotation, Std.bind_ok, WP.spec_ok]
  let q := {body.key.lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t q (.Node .Annotation) ctx rfl a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) pos.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) body.key.lead.q.depth.val
      .annotation ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  have p := paramRel.grow (b := u) more.2.2.1
  simp only [resume, resume_type, Full.MappedInput.annotation, input, Full.MappedInput.call]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_annotation, a.saved]
      exact pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2, Full.mappedCover_opt_none]
        exact ending_spec (tail := ⟨body, none⟩) (ty := none) (a.missed more reply.1)
          ⟨p, nm.grow more, marker.grow more, rfl⟩
      all_goals
        simp only [after_annotation, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨ty, _, tr, hit, rel, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .annotation) rfl a.hi hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, Initial.optReply, valid.end_eq, Full.mappedCover_hit]
    simp only [after_annotation, unpack, Std.bind_ok]
    exact ending_spec (tail := ⟨body, some item.node.id⟩)
      (a.advance more (stop := item.stop) (last := tr) (valid.lo.trans valid.gap) valid.bound tokens)
      ⟨p, nm.grow more, marker.grow more, Slot.ofNode valid.node_rel.2.2⟩

theorem marker_spec (a : Ready src s t key.lead ctx pos first ro)
    (paramRel : full.Means (specSource src) t key.parameter param) {id : Option full.NodeId}
    (nm : Slot src t id «name») :
    marker src t ⟨key, id, none⟩ pos ⦃ next u => Goal src s key.lead first
      ((input src key.lead ctx).marker key.lead.left.start.val ro param «name» pos.val) next u ⦄ := by
  simp only [marker, Full.MappedInput.marker, input]
  apply WP.spec_bind (signed.parse_optional_modifier_spec src t {key.lead.q with pos}
    ctx a.mode a.context a.ext.2.1 a.wide)
  rintro ⟨r, u⟩ ⟨more, post⟩
  dsimp only at post
  have grow := a.ext.trans more
  have p := paramRel.grow (b := u) more.2.2.1
  cases r with
  | Err e =>
    cases e
    case Miss =>
      rw [post.2, goal_none]
      exact annotation_spec (body := ⟨key, id, none⟩) (markerValue := none)
        (a.missed more post.1) p (nm.grow more) rfl
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨n, stop⟩ := pair
    obtain ⟨value, _, tr, hit, ⟨rfl, rel⟩, seen⟩ := post
    have step := Initial.Ranks.run_progress Full.grammar_checked (r := .optional_modifier)
      rfl a.hi hit
    rw [hit, Initial.optReply, goal_hit]
    exact annotation_spec (body := ⟨key, id, some n.id⟩)
      (a.advance more (stop := stop) (last := tr) step.1.le step.2 seen)
      p (nm.grow more) (Slot.ofNode rel.2.2)

end seedbed_typescript.parser.driver.mapped_body
