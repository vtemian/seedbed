import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.FullCheckedStop
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.AmbientModuleRun
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.ambient

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (id : Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  ident : full.Means (specSource src) t lead.ident id
  low : lead.start.val ≤ lead.q.pos.val
  high : lead.q.pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
    {id : Full.Node} {first : Initial.Derivation}

private theorem Ready.finish_spec (h : Ready src s t lead ctx id first)
    (u : full.Parser) (more : full.Extends t u) (b : Option full.NodeId) (block : Option Full.Node)
    (stop : Usize) (tr : Initial.Derivation)
    (valid : full.resolveOptional (full.decode (specSource src) u.nodes.val) b = some block)
    (lo : lead.q.pos.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (ht : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    finish u lead b stop ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (.hit
        (Full.ambientValue ctx lead.global lead.start.val id block stop.val) stop.val tr))) next out ⦄ := by
  let n : full.Node := ⟨⟨lead.start, stop⟩, lead.q.context,
    .ModuleDeclaration lead.ident b false false lead.global⟩
  have nameOK := h.ident.grow more.2.2.1
  unfold full.Means at nameOK
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) u.nodes.val) n =
      some (Full.ambientValue ctx lead.global lead.start.val id block stop.val) := by
    have bounds : n.span.start.val ≤ n.span.stop.val ∧
        n.span.stop.val ≤ (specSource src).length := ⟨h.low.trans lo, hi⟩
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [n, h.context, nameOK, valid]
    rfl
  rw [finish]
  apply WP.spec_mono (publish_spec more.2.1 h.width hd (full.decodeNode_span hd))
  rintro ⟨next, out⟩ ⟨big, same, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · exact Delivers.done ⟨h.ext.trans (more.trans big), Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans (more.trans big), _, _, _, rfl, ⟨item, rfl, result⟩,
    by simp [same, ht, h.tokens, Initial.Derivation.append]⟩

private theorem Ready.ending_spec (h : Ready src s t lead ctx id first)
    (u : full.Parser) (more : full.Extends t u) (same : u.log.tokens = t.log.tokens) :
    resume src u lead (.Err (.Parse .Miss)) ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.ambientEnd (specSource src) ctx lead.q.pos.val lead.q.depth.val
          lead.global lead.start.val id))) next out ⦄ := by
  rw [resume, Full.ambientEnd]
  apply WP.spec_bind (jump.checked_stop_spec src u lead.q ctx
    (h.mode.trans (congrArg specMode more.1.symm)) h.context more.2.1 h.high)
  rintro ⟨r, out⟩ result
  obtain ⟨grow, post⟩ := full.Post.retry more same result
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
    case TooLarge => exact ⟨h.ext.trans grow, post⟩
    all_goals
      refine ⟨h.ext.trans grow, ?_⟩
      rw [post]
      rfl
  | Ok stop =>
    obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
    rw [hit]
    simpa [Initial.bindReply, Initial.Derivation.append] using
      h.finish_spec out grow none none stop tr rfl limits.1 limits.2 seen

theorem Ready.body_spec (h : Ready src s t lead ctx id first) :
    body lead ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.ambientAfter (specSource src) ctx lead.q.pos.val lead.q.depth.val lead.global
          lead.start.val id (Initial.run (Full.incremental Full.driverRules)
            (specSource src) lead.q.depth.val .module_block ctx lead.q.pos.val)))) next t ⦄ := by
  rw [body, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .ModuleBlock) ctx rfl h.mode h.context h.ext.2.1)
  intro r u answer
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules)
      (specSource src) lead.q.depth.val .module_block ctx lead.q.pos.val) at answer
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  rw [driver.resume, resume_module]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Full.ambientAfter]
        exact h.ending_spec u more post.1
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, sp, means⟩, seen⟩ := post
    have hi := means.bounds.2
    rw [sp] at hi
    rw [hit, Full.ambientAfter, sp, resume]
    exact h.finish_spec u more (some p.id) (some v) p.span.stop tr
      (Option.map_eq_some_iff.mpr ⟨v, means, rfl⟩) (Initial.run_hit_le hit) hi seen

end seedbed_typescript.parser.driver.ambient
