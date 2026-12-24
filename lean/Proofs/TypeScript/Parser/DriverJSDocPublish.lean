import Proofs.TypeScript.Parser.DriverTypeAhead
import Proofs.TypeScript.Parser.DriverCursorCarry
import Proofs.TypeScript.Parser.DriverBindingWrap
import Proofs.TypeScript.Parser.DriverArrowRecord
import Spec.TypeScript.Full.JSDocParameterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript
open binding_element (OptionalNode)

private theorem publish_fresh {src : Source} {s : full.Parser} {n : full.Node} {v : Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (decode : full.decodeNode src (full.decode src s.nodes.val) n = some v)
    (span : v.span = specSpan n.span) :
    publish s n ⦃ next out => full.Extends s out ∧ out.log = s.log ∧
      ((next = .Done (.Err (.Parse .TooLarge)) ∧ U32.max < out.nodes.val.length) ∨
        ∃ p, next = .Done (.Ok (.Node p)) ∧ full.NodeRel src out p v n.span.stop.val ∧
          out.nodes.val[p.id.val]? = some n) ⦄ := by
  unfold publish
  apply WP.spec_bind (full.Parser.push_spec s n h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, size⟩ | ⟨id, rfl, hi, _, hm, ht, hn⟩)
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, rfl, Or.inl ⟨rfl, size⟩⟩
  rw [WP.spec_ok]
  refine ⟨⟨hm, ht ▸ h, ?_, by simp [ht]⟩, ht, Or.inr ⟨_, rfl, ⟨rfl, span, ?_⟩, ?_⟩⟩
  · rw [hn]
    exact List.prefix_append ..
  · rw [full.Means, hn, full.resolve_push src _ hi]
    exact decode
  · change out.nodes.val[id.val]? = some n
    rw [hn, hi, List.getElem?_append_right (Nat.le_refl _)]
    simp

abbrev result (src : reader.Input) (q : full.Request) (s : full.Parser) :=
  relatedPost (dispatch.DocParameterValue src.spec.bytes q.pos.val) s

def wrap (q : full.Request) (key : Option full.Parsed) (ty : full.Parsed) : full.Node :=
  ⟨⟨(key.getD ty).span.start, ty.span.stop⟩, q.context,
    .JsDocParameter (key.map full.Parsed.id) ty.id⟩

theorem published {src : reader.Input} {s u : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {key : Option full.Parsed} {id : Option Full.Node}
    {ty : cursor.Read} {v : Full.Node} {start : Nat} {tr : Initial.Derivation}
    (h32 : U32.max < Usize.max) (ext : full.Extends s u) (hc : q.context = full.project ctx)
    (hk : OptionalNode src.spec u key id) (prior : q.pos.val ≤ start)
    (before : ∀ p, key = some p → p.span.stop.val ≤ start)
    (valid : ty.Valid src.spec start u v ty.stop.val)
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    cursor.publish u (wrap q key ty.node) ty.stop ⦃ next out =>
      Delivers src (q.depth.val + 1) (result src q s
        (.hit (Full.Node.jsdocParameter ctx id v) ty.stop.val tr)) next out ⦄ := by
  let n := wrap q key ty.node
  let value := Full.Node.jsdocParameter ctx id v
  have head := hk.getD valid.node_rel
  have limits := head.2.2.bounds
  rw [head.2.1] at limits
  have bound : (key.getD ty.node).span.stop.val ≤ ty.node.span.stop.val := by
    cases he : key with
    | none => exact Nat.le_refl _
    | some p => exact (before p he).trans valid.lo
  have bounds : n.span.start.val ≤ n.span.stop.val ∧ n.span.stop.val ≤ src.spec.bytes.length :=
    ⟨limits.1.trans bound, valid.gap.trans valid.bound⟩
  have span : value.span = specSpan n.span := by
    change (⟨(id.getD v).span.start, v.span.stop⟩ : Span) = _
    rw [head.2.1, valid.node_rel.2.1]
    rfl
  have decode : full.decodeNode src.spec (full.decode src.spec u.nodes.val) n = some value := by
    have means := valid.node_rel.2.2
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left bounds, ← span]
    simp only [n, wrap, hc, hk.resolve, means]
    rfl
  unfold cursor.publish
  apply WP.spec_bind (publish_fresh ext.2.1 h32 decode span)
  rintro ⟨step, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, rel, found⟩)⟩
  · simp only [cursor.carry, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  simp only [cursor.carry, cursor.done]
  by_cases eq : p.span.stop = ty.stop
  · simp only [ite_eq_left eq, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext.trans more, value, _, tr, rfl, ⟨Or.inl ⟨p, rfl, ?_, rel.2⟩,
      p, n, _, _, Or.inl rfl, found, rfl⟩, ?_⟩
    · rw [eq]
    · rw [same]
      exact tokens
  simp only [ite_eq_right eq, Std.bind_ok, WP.spec_ok]
  apply Delivers.done
  refine ⟨ext.trans more, value, _, tr, rfl, ⟨Or.inr ⟨⟨p, ty.stop, rfl, rfl, rfl, rel.2⟩,
    ?_, ?_, valid.bound⟩, p, n, _, _, Or.inr ⟨_, rfl⟩, found, rfl⟩, ?_⟩
  · rw [span]
    exact prior.trans valid.lo
  · rw [span]
    exact valid.gap
  · rw [same]
    exact tokens

end seedbed_typescript.parser.driver.jsdoc_parameters
