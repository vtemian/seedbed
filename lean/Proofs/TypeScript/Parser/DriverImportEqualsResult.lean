import Proofs.TypeScript.Parser.DriverStaticImport
import Spec.TypeScript.Full.ImportEqualsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_equals

open Spec.TypeScript

open module_statement

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

private theorem resume_spec (h : Ready src s t lead ctx pos first) {key : full.NodeId}
    {v : Full.Node} (named : full.Means (specSource src) t key v) (typed : Bool) (r : Reply)
    (hp : dispatch.StagePost (dispatch.CursorValue (specSource src) pos.val) t r u
      (calls src lead.q .module_reference ctx pos.val)) :
    resume src u ⟨lead, key, typed⟩ r ⦃ next out => delivers src s lead.q
      (Initial.prependReply first (Full.equalsOperand (specSource src) ctx lead.start.val
        lead.q.depth.val typed v (calls src lead.q .module_reference ctx pos.val))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := h.ext.trans more
  rw [Full.equalsOperand]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        simp only [post.2, resume, h.saved]
        exact rollback_spec h.log grow
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨target, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have ready := h.push (tr := tr) more (valid.lo.trans valid.gap) valid.bound tokens
    rw [hit, valid.end_eq, Full.import_bind_hit, Full.prependReply_append]
    simp only [resume, unpacked, Std.bind_ok]
    apply module_statement.finish_spec ready false (build := Full.importEqualsNode ctx
      lead.start.val typed v target)
    intro state stop ext lo hi
    have boundName := named.grow (more.trans ext).2.2.1
    have means := valid.node_rel.2.2.grow ext.2.2.1
    unfold full.Means at means boundName
    refine ⟨?_, rfl⟩
    rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
    simp only [boundName, means]
    rfl

theorem call_spec (h : Ready src s t lead ctx pos first) {key : full.NodeId}
    {v : Full.Node} (named : full.Means (specSource src) t key v) (typed : Bool) :
    delivers src s lead.q (Initial.prependReply first
      (Full.equalsOperand (specSource src) ctx lead.start.val lead.q.depth.val typed v
        (calls src lead.q .module_reference ctx pos.val)))
      (.Call (.Node .ModuleReference) {lead.q with pos}
        (.Modules (.ImportEquals ⟨lead, key, typed⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := {lead.q with pos}) .ModuleReference rfl
      h.mode h.context h.ext.2.1)
  intro r out result
  rw [driver.resume, resume_module]
  exact resume_spec h named typed r result

end seedbed_typescript.parser.driver.import_equals
