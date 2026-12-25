import Proofs.TypeScript.Parser.DriverSourceAttributes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_source

open Spec.TypeScript

open module_statement

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {source : module_source.Source} {v : Full.Node}
  {owner : Full.SourceOwner}

private theorem missing (src : Full.Read.Input) (ctx : Initial.Context)
    (start pos d : Nat) (owner : Full.SourceOwner) (call : Initial.Call Full.Value)
    (first : Initial.Derivation)
    (miss : call .module_specifier (Full.moduleScope ctx owner.exported) pos = .fail .miss) :
    Initial.prependReply first (Full.sourceOperand src ctx start pos d owner call) =
      Full.missingExpressionReply src (Full.moduleScope ctx owner.exported) pos := by
  rw [Full.sourceOperand, miss, Full.recoverExpression_miss, Full.missingExpressionReply]
  cases Initial.Doc.Reader.scan ⟨(Full.moduleScope ctx owner.exported).mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem after_source_spec [src.Fresh] (h : Ready src s t head.lead ctx pos first)
    (valid : Owner.Valid src.spec t head.owner owner) (r : Reply)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec pos.val) t r u
      (calls src head.lead.q .module_specifier (Full.moduleScope ctx owner.exported) pos.val)) :
    after_source src u head pos r ⦃ next out => delivers src s head.lead.q
      (Initial.prependReply first (Full.sourceOperand src.spec ctx head.lead.start.val
        pos.val head.lead.q.depth.val owner (calls src head.lead.q))) next out ⦄ := by
  obtain ⟨more, result⟩ := post
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_source, h.saved]
      exact pending_spec h.log grow (by rw [Full.sourceOperand, result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [missing _ _ _ _ _ _ _ _ result.2, after_source]
        apply WP.spec_bind (missing_expression_spec src s u (Full.moduleScope ctx owner.exported) pos
          ((scope_mode _ _).trans (h.mode.trans (congrArg specMode more.1.symm))) grow
          (depth := head.lead.q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        simp only [after_source, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [Full.sourceOperand, result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := result
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.push (tr := tr) more (read.lo.trans read.gap) read.bound tokens
    rw [Full.sourceOperand, hit, read.end_eq]
    simp only [Full.recoverExpression, Initial.choiceReply, Full.import_bind_hit,
      Full.prependReply_append, after_source, unpacked, Std.bind_ok]
    exact attached_spec (source := ⟨head, item.node.id, item.stop⟩) ready
      (valid.grow more) read.node_rel.2.2

theorem operand_spec [src.Fresh] (h : Ready src s t head.lead ctx pos first)
    (valid : Owner.Valid src.spec t head.owner owner) :
    operand head pos ⦃ next => delivers src s head.lead.q
      (Initial.prependReply first (Full.sourceOperand src.spec ctx head.lead.start.val
        pos.val head.lead.q.depth.val owner (calls src head.lead.q))) next t ⦄ := by
  let c := Full.moduleScope ctx owner.exported
  have mode : c.mode = specMode t.mode := (scope_mode _ _).trans h.mode
  simp only [operand, h.context, valid.exported_eq, scope_eq, Std.bind_ok, WP.spec_ok]
  let q := {head.lead.q with pos, context := full.project c}
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children.cursorNode (q := q) .ModuleSpecifier rfl mode rfl h.ext.2.1)
  intro r out result
  rw [driver.resume, resume_module]
  exact after_source_spec (head := head) h valid r result

end seedbed_typescript.parser.driver.module_source
