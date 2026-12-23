import Proofs.TypeScript.Parser.DriverBranchEmit
import Proofs.TypeScript.Parser.FullTermSites
import Spec.TypeScript.Full.WhileRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.loops

open Spec.TypeScript branch

variable {src : Slice U8} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


theorem emit_spec {kind : full.Kind} {node : Full.Node} (h : Ready src s t lead ctx first)
    (hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      ⟨⟨lead.start, lead.q.pos⟩, lead.q.context, kind⟩ = some node) :
    emit t lead kind ⦃ next out => Goal src s lead (.hit node lead.q.pos.val first) next out ⦄ := by
  rw [emit]
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width hd (full.decodeNode_span hd))
  rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans more, _, _, first, rfl, ⟨item, rfl, rel⟩, by rw [log, h.tokens]⟩

theorem terminate_spec (h : Ready src s t lead ctx first)
    (bodyRel : full.Means (specSource src) t stmtId stmt)
    (testRel : full.Means (specSource src) t valueId value) :
    terminate src t lead stmtId valueId ⦃ next out => Goal src s lead (Initial.prependReply first
      (Full.doEnd (specSource src) ctx lead.q.depth.val lead.start.val lead.q.pos.val stmt value))
      next out ⦄ := by
  rw [terminate, Full.doEnd]
  apply WP.spec_bind (terminator.parse_do_while_terminator_spec src t lead.q ctx h.mode h.ext.2.1)
  rintro ⟨r, u⟩ ⟨more, post⟩
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.doTerm_committed post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok term =>
    obtain ⟨_, _, tr, hit, ⟨rfl, rfl⟩, seen⟩ := post
    let pos := match term with
      | .Written span => span.stop
      | .Inserted p _ => p
    have last : (terminator.decode term).stop = pos.val := by cases term <;> rfl
    have limits := Full.doTerm_bounds h.hi hit
    rw [last] at limits
    have ready := h.move pos more limits.1 limits.2 (tr := tr) seen
    have body := bodyRel.grow more.2.2.1
    have test := testRel.grow more.2.2.1
    have built := emit_spec (kind := .DoStatement stmtId valueId)
      (node := Full.doNode ctx lead.start.val stmt value pos.val) ready (by
        unfold full.Means at body test
        rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
        simp [branch.Lead.moved, h.context, body, test, Full.doNode]
        rfl)
    rw [hit, last]
    cases term <;> simpa [advance_eq, Initial.bindReply, Initial.prependReply,
      Initial.Derivation.append, pos] using! built

theorem reject_spec {rel : full.Parser → dispatch.Value → Full.Node → Nat → Prop}
    {err : dispatch.StageError} {z : Initial.Reply Full.Node} (h : Ready src s t lead ctx first)
    (phase : Phase) (post : dispatch.StagePost rel t (.Err err) u z)
    (answer : Initial.Reply Full.Node)
    (eq : ∀ why, z = .fail why →
      answer = Full.recoverExpression (specSource src) ctx lead.q.pos.val (.fail why)) :
    resume src u lead phase (.Err err) ⦃ next out => Goal src s lead answer next out ⦄ := by
  obtain ⟨ext, result⟩ := post
  have grow := h.ext.trans ext
  cases err with
  | Pending target =>
    simp only [resume, h.saved]
    exact pending_spec h.log grow (eq _ result.2)
  | Parse e =>
    cases e
    case Miss =>
      rw [eq _ result.2, Full.recoverExpression_miss]
      simp only [resume]
      apply WP.spec_bind (missing_expression_spec src s u ctx lead.q.pos
        (h.mode.trans (congrArg specMode ext.1.symm)) grow (depth := lead.q.depth.val + 1))
      intro k delivered
      rw [WP.spec_ok]
      exact delivered
    all_goals
      simp only [resume, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact result
    all_goals rw [eq _ result]; rfl

theorem whileBody_spec (h : Ready src s t lead ctx first)
    (testRel : full.Means (specSource src) t valueId value) :
    body lead (some valueId) ⦃ next => Goal src s lead (Initial.prependReply first
      (Full.whileEnd (specSource src) ctx (read src lead) lead.start.val lead.q.pos.val value))
      next t ⦄ := by
  rw [body, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .Statement) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (read src lead .statement ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.whileEnd, Full.branchBody]
  cases r with
  | Err err =>
    apply reject_spec h (.Body (some valueId)) post
    intro why fail
    rw [fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, ⟨item, rfl, rfl, span, valid⟩, seen⟩ := post
    have bounds := valid.bounds
    rw [span] at bounds
    have ready := h.move item.span.stop more (Initial.run_hit_le hit) bounds.2 (tr := tr) seen
    have test := testRel.grow more.2.2.1
    have built := emit_spec (kind := .WhileStatement valueId item.id)
      (node := Full.whileNode ctx lead.start.val value v) ready (by
        unfold full.Means at test valid
        rw [full.decodeNode, ite_eq_left ⟨ready.lo, ready.hi⟩]
        simp [branch.Lead.moved, h.context, test, valid, Full.whileNode, span]
        rfl)
    simpa [resume, cursor.unpack, advance_eq, hit, Full.recoverExpression, Initial.choiceReply,
      Initial.bindReply, Initial.prependReply, Initial.Derivation.append] using! built

end seedbed_typescript.parser.driver.loops
