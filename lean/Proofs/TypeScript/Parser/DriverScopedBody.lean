import Proofs.TypeScript.Parser.DriverBranchEmit
import Spec.TypeScript.Full.ScopedStatementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.«scoped»

open Spec.TypeScript branch

variable {src : Slice U8} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {head : Full.Node} {headId : full.NodeId}

theorem reject_spec {rel : full.Parser → dispatch.Value → Full.Node → Nat → Prop}
    {err : dispatch.StageError} {z : Initial.Reply Full.Node} (h : Ready src s t lead ctx first)
    (post : dispatch.StagePost rel t (.Err err) u z)
    (answer : Initial.Reply Full.Node)
    (eq : ∀ why, z = .fail why →
      answer = Full.recoverExpression (specSource src) ctx lead.q.pos.val (.fail why)) :
    reject src u lead err ⦃ next out => Goal src s lead answer next out ⦄ := by
  obtain ⟨ext, result⟩ := post
  have grow := h.ext.trans ext
  cases err with
  | Pending target =>
    simp only [reject, h.saved]
    exact pending_spec h.log grow (eq _ result.2)
  | Parse e =>
    cases e
    case Miss =>
      rw [eq _ result.2, Full.recoverExpression_miss]
      simp only [reject]
      apply WP.spec_bind (missing_expression_spec src s u ctx lead.q.pos
        (h.mode.trans (congrArg specMode ext.1.symm)) grow (depth := lead.q.depth.val + 1))
      intro k delivered
      rw [WP.spec_ok]
      exact delivered
    all_goals
      simp only [reject, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact result
    all_goals rw [eq _ result]; rfl

private theorem scopedMode (ctx : Initial.Context) (inWith : Bool) :
    (Full.scopedContext ctx inWith).mode = ctx.mode := by cases inWith <;> rfl

theorem body_spec (h : Ready src s t lead ctx first) (inWith : Bool)
    (resolved : full.Means (specSource src) t headId head) :
    body lead headId inWith ⦃ next => Goal src s lead
      (Initial.prependReply first (Full.scopedBody (specSource src) ctx lead.start.val
        lead.q.pos.val (read src lead) inWith head)) next t ⦄ := by
  let inner := Full.scopedContext ctx inWith
  let child := {lead.q with context := if inWith then {lead.q.context with in_with_statement := true}
    else lead.q.context}
  have hc : child.context = full.project inner := by
    cases inWith <;> simp only [child, inner, h.context] <;> rfl
  have hm := (scopedMode ctx inWith).trans h.mode
  have request : body lead headId inWith = ok (.Call (.Node .Statement) child
      (.Statements (.ScopedBody lead headId inWith))) := by cases inWith <;> rfl
  rw [request, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t child (.Node .Statement) inner rfl hm hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (read src lead .statement inner lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.scopedBody, Full.branchBody]
  cases r with
  | Err err =>
    apply reject_spec h post
    intro why fail
    dsimp only [inner] at fail
    rw [fail]
    cases why <;> try rfl
    simp only [Full.recoverExpression_miss, Full.missingExpressionReply, scopedMode]
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, ⟨item, rfl, rfl, span, valid⟩, seen⟩ := post
    have low := h.lo.trans (Initial.run_hit_le hit)
    have limits := valid.bounds
    rw [span] at limits
    have grow := h.ext.trans more
    let kind := if inWith then full.Kind.WithStatement headId item.id
      else full.Kind.LabeledStatement headId item.id
    let node : full.Node := ⟨⟨lead.start, item.span.stop⟩, lead.q.context, kind⟩
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val) node =
        some (Full.scopedNode ctx lead.start.val inWith head v) := by
      have prior := resolved.grow more.2.2.1
      unfold full.Means at prior valid
      rw [full.decodeNode, ite_eq_left ⟨low, limits.2⟩]
      cases inWith <;> simp [node, kind, h.context, prior, valid, Full.scopedNode, span] <;> rfl
    dsimp only [inner] at hit
    rw [hit]
    have eq : finish src u lead (headId, inWith) (.Ok (.Node item)) = publish u node := by
      cases inWith <;> simp [finish, node, kind, Std.bind_ok]
    rw [eq]
    apply WP.spec_mono (publish_spec grow.2.1 h.width hd (full.decodeNode_span hd))
    rintro ⟨next, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨child, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    exact Delivers.done ⟨grow.trans bigger, _, _, _, rfl, ⟨child, rfl, rel⟩,
      by simp [log, seen, h.tokens, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.«scoped»
