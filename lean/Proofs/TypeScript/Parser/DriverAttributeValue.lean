import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverMissing
import Spec.TypeScript.Full.AttributeEntryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.attribute_entry

open Spec.TypeScript

abbrev expression (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth
    .assignment_expression (ctx.enter .freshAssignment)

private theorem missing (src : Source) (ctx : Initial.Context) (v : Full.Node) (pos : Nat)
    (tr : Initial.Derivation) :
    Initial.prependReply tr (Full.attributeValue src ctx v pos (.fail .miss)) =
      Full.missingExpressionReply src (ctx.enter .freshAssignment) pos := by
  rw [Full.attributeValue, Full.recoverExpression_miss, Full.missingExpressionReply]
  cases Initial.scan src pos .normal (ctx.enter .freshAssignment).mode <;> rfl

private theorem finish_spec (src : Slice U8) (s t u : full.Parser) (ctx : Initial.Context)
    (p : full.Parsed) (key : Full.Node) (pos : Usize) (depth : Nat) (first : Initial.Derivation)
    (r : Reply) (hm : ctx.mode = specMode t.mode) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (rel : full.NodeRel (specSource src) t p key p.span.stop.val)
    (lo : p.span.stop.val ≤ pos.val) (hi : pos.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hp : dispatch.StagePost (NodeValue (specSource src)) t r u (expression src ctx depth pos.val)) :
    finish src u ⟨s.log.live, full.project ctx, p, pos⟩ r ⦃ next out =>
      Delivers src (depth + 1) (nodePost src s (Initial.prependReply first
        (Full.attributeValue (specSource src) ctx key pos.val
          (expression src ctx depth pos.val)))) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [finish]
      exact pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [finish, WP.spec_ok]
      case Miss =>
        rw [post.2, missing]
        apply WP.spec_bind (missing_expression_spec src s u (ctx.enter .freshAssignment) pos
          ((Initial.Context.enter_mode _ _).trans (hm.trans (congrArg specMode more.1.symm)))
          grow (depth := depth + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨value, rfl, rfl, span, means⟩, seen⟩ := post
    have progress := Full.incremental_progress (r := .assignment_expression) rfl hi hit
    have bounds := rel.2.2.bounds
    rw [rel.2.1] at bounds
    let node : full.Node :=
      ⟨⟨p.span.start, value.span.stop⟩, full.project ctx, .ImportAttribute p.id value.id⟩
    let result := Full.Node.inContext ctx (specSpan node.span) .importAttribute
      (.child key (.child v .nil))
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val)
        node = some result := by
      have valid : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length :=
        ⟨(bounds.1.trans lo).trans progress.1.le, progress.2⟩
      have firstKey := rel.2.2.grow more.2.2.1
      unfold full.Means at means firstKey
      rw [full.decodeNode, ite_eq_left valid]
      simp only [node, firstKey, means]
      rfl
    rw [hit, Full.attributeValue, rel.2.1]
    simp only [Full.recoverExpression, Initial.choiceReply, Full.import_bind_hit, span, finish]
    apply WP.spec_mono (driver.publish_spec (s := u) more.2.1 h32 hd rfl)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node', rfl, finished⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node', rfl, finished⟩, ?_⟩
    simp [same, seen, ht, Initial.Derivation.append]

theorem colon_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (p : full.Parsed) (key : Full.Node) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t p key p.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    colon src t q s.log.live p ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.attributeAfterName (specSource src) ctx
        (expression src ctx q.depth.val) key p.span.stop.val))) k u ⦄ := by
  unfold colon Full.attributeAfterName
  apply WP.spec_bind (import_token.take_spec src t p.span.stop .Colon .Required ctx
    (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 True.intro)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .Colon = .colon by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok delim =>
    obtain ⟨_, _, middle, hit, ⟨_, rfl, _, lo, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, Full.prependReply_append]
    simp only [full.Request.fresh_assignment_eq, Std.bind_ok]
    erw [WP.spec_ok]
    have mode := hm.trans (congrArg specMode grow.1.symm)
    apply Delivers.call (Nat.lt_succ_self _)
      (ih u (q.freshAt delim.stop) (.Node .AssignmentExpression) (ctx.enter .freshAssignment)
        rfl ((Initial.Context.enter_mode _ _).trans mode) (q.freshAt_project _ hc) more.2.1)
    intro r out result
    rw [resume, resume_type, hc]
    exact finish_spec src s u out ctx p key delim.stop q.depth.val (tr.append middle)
      r mode h h32 grow (rel.grow more) lo hi
      (by simp [seen, ht, Initial.Derivation.append]) result

end seedbed_typescript.parser.driver.attribute_entry
