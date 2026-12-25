import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverImportClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_body

open Spec.TypeScript

abbrev operand (src : reader.Input) (ctx : Initial.Context) (depth pos : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .type ctx pos

abbrev options (src : reader.Input) (ctx : Initial.Context) (depth pos : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .import_type_attributes ctx pos

abbrev afterArg (src : reader.Input) (ctx : Initial.Context) (kw : Token) (depth : Nat)
    (arg : Full.Node) (pos : Nat) :=
  Initial.bindReply (Initial.optReply pos (options src ctx depth pos)) (closing src ctx kw arg)

variable {src : reader.Input} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {kw : Token} {first : Initial.Derivation}

private theorem Ready.options_spec [src.Fresh] {p : cursor.Read} (h : Ready src s t lead ctx kw first p.stop)
    (origin : Nat) (arg : Full.Node) (means : full.Means src.spec t p.node.id arg) :
    Delivers src (lead.q.depth.val + 1)
      (nodePost src s (deliver src ctx lead.q.depth.val origin first
        (afterArg src ctx kw lead.q.depth.val arg p.stop.val)))
      (.Call (.Node .ImportTypeAttributes) { lead.q with pos := p.stop }
        (.Types (.ImportOptions lead p))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t { lead.q with pos := p.stop } (.Node .ImportTypeAttributes)
      ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.AtValue src.spec) t r u
    (options src ctx lead.q.depth.val p.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  have arg' := means.grow (b := u) more.2.2.1
  simp only [resume, resume_type, afterArg]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_options, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have next := h.advance u p.stop {} more (Nat.le_refl _) h.bounds.2 (by simp [reply.1])
        rw [reply.2, Initial.optReply, Full.import_bind_hit, deliver, Full.prependReply_append]
        exact next.close_spec origin p.node.id none arg none arg' rfl
      all_goals
        simp only [after_options, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨attrs, _, tr, hit, ⟨value, stop, rfl, rfl, _, _, valid⟩, seen⟩ := reply
    have progress := Full.Read.incremental_progress (r := .import_type_attributes) rfl h.bounds.2 hit
    have next := h.advance u stop tr more progress.1.le progress.2 seen
    rw [hit, Initial.optReply, Full.import_bind_hit, deliver, Full.prependReply_append]
    apply next.close_spec origin p.node.id (some value.id) arg (some attrs) arg'
    unfold full.Means at valid
    rw [full.resolveOptional, valid]
    rfl

theorem Ready.operand_spec [src.Fresh] (h : Ready src s t lead ctx kw first lead.q.pos) (origin : Nat) :
    Delivers src (lead.q.depth.val + 1)
      (nodePost src s (deliver src ctx lead.q.depth.val origin first (Initial.bindReply
        (Initial.cutReply lead.q.pos.val (operand src ctx lead.q.depth.val lead.q.pos.val))
        (afterArg src ctx kw lead.q.depth.val))))
      (.Call (.Node .Type) lead.q (.Types (.ImportOperand lead))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := lead.q) (ctx := ctx) .«Type» rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (operand src ctx lead.q.depth.val lead.q.pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  simp only [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_operand, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_operand, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨arg, _, tr, hit, hv, seen⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type) rfl h.bounds.2 hit
    obtain ⟨p, read, rel⟩ := cursor.unpack_spec hv progress.1.le
    rw [rel.end_eq] at hit progress
    have next := h.advance u p.stop tr more progress.1.le progress.2 seen
    rw [hit, Full.import_cut_hit, Full.import_bind_hit, deliver, Full.prependReply_append]
    simp only [after_operand, read, Std.bind_ok, WP.spec_ok]
    exact next.options_spec (p := p) origin arg rel.node_rel.2.2

end seedbed_typescript.parser.driver.import_body
