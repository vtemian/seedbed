import Proofs.TypeScript.Parser.DriverFunctionStop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {tail : Tail} {build : Full.FunctionBuilder}
  {types : Option Full.Delimited} {ps : Full.Delimited} {first : Initial.Derivation}
  {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

theorem body_spec (h : Ready src s t tail.head ctx scope kind pos first)
    (valid : tail.Valid (specSource src) t ctx build types ps)
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (hi : pos.val ≤ (specSource src).length) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
      (calls src tail.head.key.q .function_body (scope.enter (.functionBody kind)) pos.val)) :
    let head := tail.head
    after_body src u tail (ty, pos) r ⦃ next out => delivers src s head.key.q
      (Initial.prependReply first (endReply src head.key.q scope pos.val head.anchor.val
        (calls src head.key.q .function_body (scope.enter (.functionBody kind)) pos.val)
        (build types ps v))) next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have current := valid.grow more.2.2.1
  have resolved := arrow.optional_grow ht more.2.2.1
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_body, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; cases build types ps v <;> rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2]
        exact stop_spec (h.move more post.1) current resolved hi
      all_goals
        simp only [after_body]
        erw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; cases build types ps v <;> rfl
  | Ok x =>
    obtain ⟨block, _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := post
    have same : block.span.stop = item.span.stop.val := congrArg Span.stop rel.2.1
    have bound := rel.2.2.bounds.2
    rw [same] at bound
    have ready := h.push (tr := tr) (stop := item.span.stop) more
      ((Initial.run_hit_le hit).trans rel.1.le) seen
    have hb : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.id) = some (some block) := Option.map_eq_some_iff.mpr ⟨block, rel.2.2, rfl⟩
    rw [hit, rel.1]
    cases eq : build types ps v <;>
      simp only [after_body, endReply, Initial.cutReply, Initial.bindReply, Initial.prependReply,
        Initial.Derivation.append, List.append_nil, same] <;>
      apply emit_spec ready current resolved hb bound <;> rw [eq]
    · exact .expression _ _ _ same
    · exact .declaration _ _ _

end seedbed_typescript.parser.driver.function_signature
