import Proofs.TypeScript.Parser.DriverMemberBang
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

theorem Ready.tag_spec (h : p.Ready t) (recur : p.Recur) :
    p.sends (Full.accessTagged p.source p.ctx p.site p.read p.cursor) (.Call (.Node .TaggedTemplate) p.child (.Members (.Tag p.input))) t := by
  rw [Full.accessTagged]
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Node .TaggedTemplate) p.context)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue p.source) t r u
    (p.read .tagged_template p.ctx p.cursor) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  rw [resume, resume_member]
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_tag, p.saved]
      apply pending_spec p.valid grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_tag, Full.accessChild, Initial.choiceReply]
        exact (h.move more reply.1).non_null_spec recur
      all_goals
        simp only [after_tag, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨item, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .tagged_template) rfl h.bounds.2 hit
    rw [rel.1] at progress
    rw [hit, rel.1]
    simp only [after_tag, Full.accessChild, Initial.choiceReply]
    exact h.append_spec recur _ (.tagged value) _ "tagged" tr more progress tokens
      (by rw [← rel.1]; exact Full.Read.run_logical (src := p.source) h.bounds.2 hit)
      (h.tagged_projects more progress rel.2.2)

theorem Ready.element_spec (h : p.Ready t) (recur : p.Recur) :
    p.sends (Initial.choiceReply
      (Full.accessChild p.site "element" p.cursor .element (p.read .element_access p.ctx p.cursor))
      (Full.accessTagged p.source p.ctx p.site p.read p.cursor))
      (.Call (.Node .ElementAccess) p.child (.Members (.Element p.input))) t := by
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Node .ElementAccess) p.context)
  intro r u post
  change dispatch.StagePost (dispatch.AtValue p.source) t r u
    (p.read .element_access p.ctx p.cursor) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  rw [resume, resume_member]
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_element, p.saved]
      apply pending_spec p.valid grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_element, Full.accessChild, Initial.choiceReply]
        simp only [tag, request, Std.bind_ok, WP.spec_ok]
        exact (h.move more reply.1).tag_spec recur
      all_goals
        simp only [after_element, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨item, endPos, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .element_access) rfl h.bounds.2 hit
    rw [rel.1] at progress
    rw [hit, rel.1]
    simp only [after_element, Full.accessChild, Initial.choiceReply]
    exact h.append_spec recur _ (.element value) _ "element" tr more progress tokens
      (by rw [← rel.1]; exact Full.Read.run_logical (src := p.source) h.bounds.2 hit)
      (h.element_projects more progress rel.2.2.2)

end seedbed_typescript.parser.driver.member.Path
