import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.FullCallTarget
import Spec.TypeScript.Full.ConstructorRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.constructor

open Spec.TypeScript

private theorem publish_new (src : Slice U8) (s t : full.Parser) (ctx : Initial.Context)
    (kw : token.Token) (ctor : full.Parsed) (v : Full.Node) (stop : Usize)
    (args : Option full.Items) (xs : Option Full.Delimited) (depth : Nat) (tr : Initial.Derivation)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (bounds : kw.span.start.val ≤ stop.val ∧ stop.val ≤ (specSource src).length)
    (means : full.Means (specSource src) t ctor.id v)
    (resolved : full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val)
      args = some (xs.map Full.Delimited.items))
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    publish t ⟨⟨kw.span.start, stop⟩, full.project ctx, .NewExpression ctor.id args⟩ ⦃ next out =>
      Delivers src depth (nodePost src s
        (.hit (Full.Node.construct ctx (specToken kw) v xs stop.val) stop.val tr)) next out ⦄ := by
  let node : full.Node := ⟨⟨kw.span.start, stop⟩, full.project ctx, .NewExpression ctor.id args⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.Node.construct ctx (specToken kw) v xs stop.val) := by
    have target := means.callTarget
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, means, resolved, Full.Node.construct, target]
    rfl
  apply WP.spec_mono (driver.publish_spec (s := t) ext.2.1 h32 hd rfl)
  rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans more, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans more, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
    rw [same]
    exact tokens

theorem call_arguments (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token) (ctor : full.Parsed) (v : Full.Node)
    (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (bounds : kw.span.start.val ≤ ctor.span.stop.val ∧ ctor.span.stop.val ≤ (specSource src).length)
    (means : full.Means (specSource src) t ctor.id v)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.bindReply (.hit (specToken kw, v) ctor.span.stop.val first)
        (Full.constructReply ctx (Initial.run (Full.incremental Full.driverRules)
          (specSource src) q.depth.val .arguments ctx))))
      (.Call (.Delimited .Arguments) { q with pos := ctor.span.stop }
        (.ConstructorArguments ⟨s.log.live, q, kw.span⟩ ctor)) t := by
  let child := { q with pos := ctor.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Delimited .Arguments) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .arguments ctx ctor.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have ctorRel := means.grow (b := u) more.2.2.1
  rw [resume]
  simp only [Initial.bindReply, Full.constructReply]
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_arguments]
      apply pending_spec h grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_arguments, hc, Initial.markReply, Initial.optReply]
        apply publish_new src s u ctx kw ctor v ctor.span.stop none none _ _ h32 grow bounds ctorRel rfl
        simp [reply.1, ht, Initial.Derivation.append]
      all_goals
        simp only [after_arguments, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have step := Full.incremental_progress (r := .arguments) rfl bounds.2 hit
    have lo := bounds.1.trans step.1.le
    rw [rel.cursor] at lo
    rw [hit, rel.cursor]
    simp only [after_arguments, hc, Initial.markReply, Initial.optReply]
    refine publish_new src s u ctx kw ctor v span.stop (some items) (some value) _ _ h32 grow
      ⟨lo, rel.bound⟩ ctorRel ?_ ?_
    · rw [full.resolveOptionalItems, rel.inner.2]
      rfl
    · simp [tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.constructor
