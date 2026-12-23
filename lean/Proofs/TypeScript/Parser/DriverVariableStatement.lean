import Proofs.TypeScript.Parser.DriverVariableAhead
import Proofs.TypeScript.Parser.FullCheckedStop
import Spec.TypeScript.Full.VariableStatementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.variable_statement

open Spec.TypeScript

private theorem finish_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (group : full.Parsed) (decls : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t group decls group.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish src t q (.Ok (.Node group)) ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.variableStatementFinish (specSource src) ctx q.depth.val decls group.span.stop.val)))
      next u ⦄ := by
  let endReq := { q with pos := group.span.stop }
  have bounds := rel.2.2.bounds
  rw [rel.2.1] at bounds
  rw [finish, Full.variableStatementFinish]
  apply WP.spec_bind (jump.checked_stop_spec src t endReq ctx hm hc ext.2.1 bounds.2)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      simp only [endReq] at post
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
    let node : full.Node := ⟨⟨group.span.start, ending⟩, q.context, .VariableStatement group.id⟩
    let value := Full.Node.inContext ctx (specSpan node.span) .variableStatement
      (.optionalMany none (.child decls .nil))
    have decoded : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        node = some value := by
      have child := (rel.grow more).2.2
      unfold full.Means at child
      rw [full.decodeNode, ite_eq_left ⟨bounds.1.trans limits.1, limits.2⟩]
      simp only [node, hc, child]
      rfl
    apply WP.spec_mono (publish_spec grow.2.1 h32 decoded rfl)
    rintro ⟨next, out⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    simp only [endReq] at hit
    rw [hit, rel.2.1]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨p, rfl, result⟩,
      by simp [log, ht, seen, Initial.Derivation.append]⟩

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s.mode q ⦃ k => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .variable_statement ctx q.pos.val)) k s ⦄ := by
  rw [Full.run_incremental_variable_statement _ rfl, Full.variableStatementReply, start]
  apply WP.spec_bind (lead_spec src s.mode q.pos ctx hm)
  rintro _ rfl
  cases Full.variableAhead (specSource src) ctx q.pos.val with
  | none =>
    simp only [Option.isSome_none, Bool.not_false, ↓reduceIte, failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | some kind =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    apply Delivers.tagged
    let child := { q with context := { q.context with allow_in := true } }
    have context : child.context = full.project (ctx.enter .allowIn) := by
      simp only [child, hc]
      rfl
    apply Delivers.call (Nat.lt_succ_self _)
      (ih s child (.Node .DeclarationList) (ctx.enter .allowIn) rfl hm context h)
    intro r t answer
    change dispatch.StagePost (NodeValue (specSource src)) s r t
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        q.depth.val .declaration_list (ctx.enter .allowIn) q.pos.val) at answer
    obtain ⟨ext, post⟩ := answer
    rw [Full.variableStatementBody]
    cases r with
    | Err err =>
      simp only [resume, resume_statement, finish, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
      cases err with
      | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
        case TooLarge => exact post
        all_goals rw [post]; rfl
    | Ok value =>
      obtain ⟨decls, _, first, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := post
      rw [hit, Full.import_bind_hit, resume, resume_statement]
      exact finish_spec src s t q ctx p decls first (hm.trans (congrArg specMode ext.1.symm))
        hc h32 ext ⟨rfl, span, means⟩ tokens

end seedbed_typescript.parser.driver.variable_statement
