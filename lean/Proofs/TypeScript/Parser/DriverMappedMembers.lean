import Proofs.TypeScript.Parser.DriverMappedClose
import Proofs.TypeScript.Parser.FullCheckedStop
import Spec.TypeScript.Full.CompoundRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_body

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {lead : mapped.Opening} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {ro : Option Full.Node}
  {key : Key} {param : Full.Node} {«name» markerValue ty : Option Full.Node}
  {body : Body} {tail : Tail}

private theorem members_spec [src.Fresh] (a : Ready src s t tail.body.key.lead ctx pos first ro)
    (f : Resolved src t tail param «name» markerValue ty) :
    Goal src s tail.body.key.lead first
      ((input src tail.body.key.lead ctx).members (fields tail ro param «name» markerValue ty) pos.val)
      (.Call (.Items .TypeMemberList) {tail.body.key.lead.q with pos}
        (.Types (.MappedMembers tail))) t := by
  let q := {tail.body.key.lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t q (.Items .TypeMemberList) ctx rfl a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.MembersValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec tail.body.key.lead.q.depth.val
      .type_member_list ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  simp only [resume, resume_type, Full.MappedInput.members, input, Full.MappedInput.call]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_members, a.saved]
      exact pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_members, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨ms, _, tr, hit, ⟨items, rfl, listed⟩, seen⟩ := reply
    have span := Full.incremental_type_member_list_span hit
    have rel := listed.bounded (by rw [span]; exact a.hi)
    have start : pos.val = items.span.start.val :=
      (congrArg Span.start span).symm.trans (congrArg Span.start rel.span)
    have ready := a.advance more (stop := items.span.stop) (last := tr)
      (start.le.trans rel.bounds.1) rel.bounds.2 seen
    erw [hit, rel.1, Full.mappedCover_hit]
    exact close_spec ready (f.grow more) ⟨rfl, rel.2⟩

theorem ending_spec [src.Fresh] (a : Ready src s t tail.body.key.lead ctx pos first ro)
    (f : Resolved src t tail param «name» markerValue ty) :
    ending src t tail pos ⦃ next u => Goal src s tail.body.key.lead first
      ((input src tail.body.key.lead ctx).ending (fields tail ro param «name» markerValue ty) pos.val)
      next u ⦄ := by
  simp only [ending, Full.MappedInput.ending, input]
  apply WP.spec_bind (jump.read_checked_stop_spec src t {tail.body.key.lead.q with pos} ctx
    a.mode a.context a.ext.2.1 a.hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  dsimp only at post
  have grow := a.ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.Read.checkedStopReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨_, _, tr, hit, ⟨⟨lo, hi⟩, _, rfl⟩, seen⟩ := post
    erw [hit, goal_hit, WP.spec_ok]
    exact members_spec (a.advance more (stop := stop) (last := tr) lo hi seen) (f.grow more)

end seedbed_typescript.parser.driver.mapped_body
