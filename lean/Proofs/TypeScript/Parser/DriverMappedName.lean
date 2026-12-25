import Proofs.TypeScript.Parser.DriverMappedMarker
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.mapped_body

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {lead : mapped.Opening} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {ro : Option Full.Node}
  {key : Key} {param : Full.Node} {«name» markerValue ty : Option Full.Node}
  {body : Body} {tail : Tail}

private theorem bracket_spec [src.Fresh] (a : Ready src s t key.lead ctx pos first ro)
    (paramRel : full.Means src.spec t key.parameter param) {id : Option full.NodeId}
    (nm : Slot src t id «name») :
    bracket src t key id pos ⦃ next u => Goal src s key.lead first
      ((input src key.lead ctx).bracket key.lead.left.start.val ro param «name» pos.val) next u ⦄ := by
  have probe : key.lead.q.context.type_probe = ctx.flags.typeProbe := by rw [a.context]; rfl
  simp only [bracket, Full.MappedInput.bracket, input, probe]
  apply WP.spec_bind (type_close.read_spec src t pos .RightBracket ctx a.mode a.ext.2.1 a.hi)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightBracket = .rightBracket by rfl] at post
  have grow := a.ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨_, _, tr, hit, ⟨_, rfl, le, bound⟩, seen⟩ := post
    rw [hit, goal_hit]
    exact marker_spec (key := key) (a.advance more (stop := stop) (last := tr) le bound seen)
      (paramRel.grow more.2.2.1) (nm.grow more)

private theorem name_spec [src.Fresh] (a : Ready src s t key.lead ctx pos first ro)
    (paramRel : full.Means src.spec t key.parameter param) :
    Goal src s key.lead first
      ((input src key.lead ctx).remap key.lead.left.start.val ro param pos.val)
      (.Call (.Node .Remap) {key.lead.q with pos} (.Types (.MappedName key pos))) t := by
  let q := {key.lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t q (.Node .Remap) ctx rfl a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec key.lead.q.depth.val
      .remap ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  have p := paramRel.grow (b := u) more.2.2.1
  simp only [resume, resume_type, Full.MappedInput.remap, input, Full.MappedInput.call]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_name, a.saved]
      exact pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2, Full.mappedCover_opt_none]
        exact bracket_spec (key := key) (id := none) («name» := none) (a.missed more reply.1) p rfl
      all_goals
        simp only [after_name, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨n, _, tr, hit, rel, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .remap) rfl a.hi hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, Initial.optReply, valid.end_eq, Full.mappedCover_hit]
    simp only [after_name, unpack, Std.bind_ok]
    exact bracket_spec (key := key)
      (a.advance more (stop := item.stop) (last := tr) (valid.lo.trans valid.gap) valid.bound tokens)
      p (Slot.ofNode valid.node_rel.2.2)

theorem parameter_spec [src.Fresh] (a : Ready src s t lead ctx pos first ro) :
    Goal src s lead first ((input src lead ctx).parameter lead.left.start.val ro pos.val)
      (.Call (.Node .MappedTypeParameter) {lead.q with pos} (.Types (.MappedKey lead pos))) t := by
  let q := {lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t q (.Node .MappedTypeParameter) ctx rfl a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val
      .mapped_type_parameter ctx pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  simp only [resume, resume_type, Full.MappedInput.parameter, input, Full.MappedInput.call]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [mapped.after_parameter, a.saved]
      exact pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [mapped.after_parameter, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ⟨n, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .mapped_type_parameter) rfl a.hi hit
    simp only [hit, Initial.cutReply, rel.1, Full.mappedCover_hit]
    simp only [mapped.after_parameter, remap, Std.bind_ok, WP.spec_ok]
    exact name_spec (key := ⟨lead, n.id⟩)
      (a.advance more (stop := n.span.stop) (last := tr) (progress.1.le.trans rel.1.le)
        (rel.1.ge.trans progress.2) tokens) rel.2.2

end seedbed_typescript.parser.driver.mapped_body
