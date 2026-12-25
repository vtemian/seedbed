import Proofs.TypeScript.Parser.DriverModuleStatement
import Spec.TypeScript.Full.ExportValueRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.export_value

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation}

abbrev valueContext (ctx : Initial.Context) := (ctx.enter .exportBody).enter .freshAssignment

private theorem missing (src : Full.Read.Input) (ctx : Initial.Context) (start pos d : Nat)
    (equals : Bool) (first : Initial.Derivation) :
    Initial.prependReply first (Full.exportValueOperand src ctx start pos d equals (.fail .miss)) =
      Full.missingExpressionReply src (valueContext ctx) pos := by
  rw [Full.exportValueOperand, Full.recoverExpression_miss, Full.missingExpressionReply]
  cases Initial.Doc.Reader.scan ⟨(valueContext ctx).mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem resume_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (equals : Bool) (r : Reply)
    (hp : dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
      (calls src lead.q .assignment_expression (valueContext ctx) pos.val)) :
    resume src u lead (equals, pos) r ⦃ next out => delivers src s lead.q
      (Initial.prependReply first (Full.exportValueOperand src.spec ctx lead.start.val
        pos.val lead.q.depth.val equals
        (calls src lead.q .assignment_expression (valueContext ctx) pos.val))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, missing, resume]
        apply WP.spec_bind (missing_expression_spec src s u (valueContext ctx) pos
          (by exact h.mode.trans (congrArg specMode more.1.symm)) grow
          (depth := lead.q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        simp only [resume]
        erw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.push (tr := tr) more (valid.lo.trans valid.gap) valid.bound tokens
    rw [hit, valid.end_eq, Full.exportValueOperand]
    simp only [Full.recoverExpression, Initial.choiceReply, Full.import_bind_hit,
      Full.prependReply_append, resume, unpacked, Std.bind_ok]
    apply module_statement.finish_spec ready true (build := Full.exportValueNode ctx
      lead.start.val equals v)
    intro state stop ext lo hi
    have means := valid.node_rel.2.2.grow ext.2.2.1
    unfold full.Means at means
    refine ⟨?_, rfl⟩
    rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
    simp only [means]
    rfl

theorem operand_spec [src.Fresh] (h : Ready src s t lead ctx pos first) (equals : Bool) :
    operand lead equals pos ⦃ k => delivers src s lead.q
      (Initial.prependReply first (Full.exportValueOperand src.spec ctx lead.start.val
        pos.val lead.q.depth.val equals
        (calls src lead.q .assignment_expression (valueContext ctx) pos.val))) k t ⦄ := by
  let q := { lead.q with context := full.project (ctx.enter .exportBody) }
  simp only [operand, h.context, scope_eq, full.Request.fresh_assignment_eq, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := q.freshAt pos) (ctx := valueContext ctx)
      .AssignmentExpression rfl h.mode (q.freshAt_project _ rfl) h.ext.2.1)
  intro r out result
  rw [driver.resume, resume_module]
  exact resume_spec h equals r result

end seedbed_typescript.parser.driver.export_value
