import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.HeritageClauseRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage_clause

open Spec.TypeScript

theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (isExtends : Bool) {depth : Nat} (hc : head.context = full.project ctx)
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish t head isExtends ⦃ next u => Delivers src depth (nodePost src s
      (Initial.prependReply first (Full.heritageFinish isExtends (specSource src)
        ctx head.start.val items))) next u ⦄ := by
  unfold finish Full.heritageFinish
  have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
  rw [hc, cursor]
  let node : full.Node := ⟨⟨head.start, head.items.span.stop⟩, full.project ctx,
    .HeritageClause isExtends head.items⟩
  let value := Full.Node.inContext ctx (specSpan node.span) .heritageClause
    (.token (Full.heritageWord isExtends) (Full.heritageWord_mem isExtends) (.many items .nil))
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ (specSource src).length :=
      ⟨valid.lo.trans valid.rel.bounds.1, valid.rel.bounds.2⟩
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, valid.rel.2]
    rfl
  apply WP.spec_mono (driver.publish_spec (s := t) ext.2.1 h32 hd rfl)
  rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans bigger, Or.inl size⟩
  apply Delivers.done
  refine ⟨ext.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩, ?_⟩
  simp [same, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.heritage_clause
