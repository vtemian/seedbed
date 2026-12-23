import Proofs.TypeScript.Parser.DriverFunctionHead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context} {key : Key}
  {kind : Initial.FunctionKind} {build : Full.FunctionBuilder} {first : Initial.Derivation}

theorem after_types_spec (h : Before src s t key ctx kind build first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src key.q .type_parameters (key.innerContext ctx) key.q.pos.val)) :
    after_types src u key r ⦃ next out => delivers src s key.q
      (Initial.prependReply first (Full.functionTypes (specSource src) (key.innerContext ctx)
        key.q.pos.val key.q.depth.val (calls src key.q) kind key.anchor.val (key.exported ctx) build))
      next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  rw [Full.functionTypes]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_types, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Initial.bindReply_pure]
        exact h.advance more (pos := key.q.pos) (Nat.le_refl _) (tr := first)
          (by rw [post.1, h.tokens]) (items := none) (ts := none) rfl
      all_goals
        simp only [after_types, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ts, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have advance := (Initial.run_hit_le hit).trans rel.cursor.le
    rw [hit, rel.cursor, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact h.advance more (pos := span.stop) advance (tr := first.append tr)
      (by simp [seen, h.tokens, Initial.Derivation.append]) (items := some items) (ts := some ts)
      (Option.map_eq_some_iff.mpr ⟨ts.items, rel.inner.2, rfl⟩)

theorem types_spec (src : Slice U8) (s t : full.Parser) (key : Key) (ctx : Initial.Context)
    (kind : Initial.FunctionKind) (build : Full.FunctionBuilder) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : key.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src key.q.depth.val)
    (saved : key.saved = s.log.live) (ext : full.Extends s t)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (lo : key.start.val ≤ key.q.pos.val) (gen : key.generator = kind.isGenerator)
    (isAsync : key.is_async = kind.isAsync)
    (own : Owner.Valid (specSource src) t ctx key.start key.owner build) :
    types key ⦃ next => delivers src s key.q
      (Initial.prependReply first (Full.functionTypes (specSource src) (key.innerContext ctx)
        key.q.pos.val key.q.depth.val (calls src key.q) kind key.anchor.val (key.exported ctx) build))
      next t ⦄ := by
  have ready : Before src s t key ctx kind build first :=
    ⟨hm, hc, h, h32, ih, saved, ext, ht, lo, gen, isAsync, own⟩
  let c := key.innerContext ctx
  let q := { key.q with context := full.project c }
  simp only [types, expression_eq, Std.bind_ok, hc, inner_eq, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Delimited .TypeParameters) c rfl ((key.inner_mode ctx).trans hm) rfl ext.2.1)
  intro r u post
  simp only [driver.resume, resume_signature, resume]
  exact after_types_spec ready u r post

end seedbed_typescript.parser.driver.function_signature
