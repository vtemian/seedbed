import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverCut
import Spec.TypeScript.Full.VariableListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declarations

open Spec.TypeScript

theorem finish_spec (src : Slice U8) (s t : full.Parser) (head : list.Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (kind : full.DeclarationKind) (absent : Bool) {depth : Nat}
    (hc : head.context = full.project ctx) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish t head kind absent ⦃ next u => Delivers src depth (nodePost src s
      (Initial.prependReply first (Full.variableFinish kind.spec absent (specSource src)
        ctx head.start.val items))) next u ⦄ := by
  let node : full.Node := ⟨⟨head.start, head.items.span.stop⟩, head.context,
    .VariableDeclarationList kind head.items absent⟩
  let value := Full.Node.mk (specSpan node.span) .variableDeclarationList (.many items .nil)
    { Full.Flags.ofContext ctx with declarationKind := some kind.spec, missingDeclarations := absent }
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ (specSource src).length :=
      ⟨valid.lo.trans valid.rel.bounds.1, valid.rel.bounds.2⟩
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, hc, valid.rel.2]
    rfl
  have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
  rw [finish, Full.variableFinish, cursor]
  apply WP.spec_mono (publish_spec ext.2.1 h32 hd rfl)
  rintro ⟨next, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
  apply Delivers.done
  exact ⟨ext.trans more, value, head.items.span.stop.val, first.append {}, rfl,
    ⟨item, rfl, rel⟩, by simp [same, ht, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.declarations
