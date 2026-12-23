import Proofs.TypeScript.Parser.DriverFunctionKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


open function_signature

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {n : Name} {first : Initial.Derivation}

private theorem resume_spec (h : Ready src s t n.lead ctx n.anchor first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
      (calls src n.lead.q .binding_identifier ((n.value ctx).nameContext ctx) n.anchor.val)) :
    let l := n.lead
    resume u n r ⦃ next out => delivers src s l.q
      (Initial.prependReply first (Initial.bindReply
        (Initial.optReply n.anchor.val
          (calls src l.q .binding_identifier ((n.value ctx).nameContext ctx) n.anchor.val))
        fun ident p => Full.functionTypes (specSource src) ((n.value ctx).inner ctx)
          p l.q.depth.val (calls src l.q) (n.value ctx).kind
          n.anchor.val ((n.value ctx).exported ctx) ((n.value ctx).build ctx ident))) next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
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
        rw [post.2, Initial.optReply, Initial.bindReply_pure]
        simp only [resume]
        apply WP.spec_bind (signature_spec h (id := none) (v := none) (pos := n.anchor)
          (tr := first) more (by rw [post.1, h.tokens]) (Nat.le_refl _) rfl)
        intro k done
        rw [WP.spec_ok]
        exact done
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := post
    have advance := (Initial.run_hit_le hit).trans rel.1.le
    rw [hit, rel.1, Initial.optReply, signature.prepend_bind]
    simp only [resume]
    apply WP.spec_bind (signature_spec h (id := some item.id) (v := some v) (pos := item.span.stop)
      (tr := first.append tr) more (by simp [seen, h.tokens, Initial.Derivation.append]) advance
      (Option.map_eq_some_iff.mpr ⟨v, rel.2.2, rfl⟩))
    intro k done
    rw [WP.spec_ok]
    exact done

private theorem or_ok (a b : Bool) : (if a then ok true else ok b) = ok (a || b) := by
  cases a <;> rfl

theorem name_context_eq (n : Name) (ctx : Initial.Context)
    (hc : n.lead.q.context = full.project ctx) :
    name_context n = ok (full.project ((n.value ctx).nameContext ctx)) := by
  cases he : n.lead.expression
  · simp only [name_context, Name.value, Full.FunctionLead.nameContext, he, hc,
      Bool.false_eq_true, ↓reduceIte]
  simp only [name_context, Name.value, Full.FunctionLead.nameContext, he, hc, ↓reduceIte,
    is_async_eq, inner_eq, Std.bind_ok, or_ok, Full.functionKind_async, Full.functionKind_generator]
  cases hs : n.star <;>
    cases hy : ctx.flags.yieldContext <;> cases ha : ctx.flags.awaitContext <;>
    simp [full.project, Initial.Context.enter, Initial.ContextFlags.enter,
      Full.functionKind_async, Full.functionKind_generator, hy, ha]

theorem request_spec (h : Ready src s t n.lead ctx n.anchor first) :
    let l := n.lead
    request n ⦃ next => delivers src s l.q
      (Initial.prependReply first (Initial.bindReply
        (Initial.optReply n.anchor.val
          (calls src l.q .binding_identifier ((n.value ctx).nameContext ctx) n.anchor.val))
        fun ident p => Full.functionTypes (specSource src) ((n.value ctx).inner ctx)
          p l.q.depth.val (calls src l.q) (n.value ctx).kind
          n.anchor.val ((n.value ctx).exported ctx) ((n.value ctx).build ctx ident))) next t ⦄ := by
  dsimp only
  rw [request, name_context_eq n ctx h.context, Std.bind_ok, WP.spec_ok]
  let c := (n.value ctx).nameContext ctx
  let q : full.Request := ⟨n.anchor, n.lead.q.depth, full.project c⟩
  have hm : c.mode = specMode t.mode := by
    unfold c Full.FunctionLead.nameContext
    split <;> exact h.mode
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t q (.Node .BindingIdentifier) c rfl hm rfl h.ext.2.1)
  intro r u post
  simp only [driver.resume, resume_signature]
  exact resume_spec h u r post

end seedbed_typescript.parser.driver.functions
