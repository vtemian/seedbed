import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.NamespaceWordEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.namespace_word

open Spec.TypeScript

theorem namespace_publish {s t : full.Parser} {src : Source} {ctx : Initial.Context}
    {star kw : token.Token} {p : full.Parsed} {v : Full.Node} {stop : Nat}
    {tr : Initial.Derivation} (rel : full.NodeRel src t p v stop)
    (bounds : star.span.start.val ≤ stop ∧ stop ≤ src.length)
    (grow : full.Extends s t) (h32 : U32.max < Usize.max) (pos : Nat) (exporting : Bool)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++
      Full.HintReport.atom (specToken star) ++ Full.HintReport.atom (specToken kw) ++ tr.observed) :
    full.Parser.push t ⟨⟨star.span.start, p.span.stop⟩, full.project ctx,
        if exporting then .NamespaceExport p.id else .NamespaceImport p.id⟩ ⦃ r out =>
      full.NodePost src s r out (Full.namespaceWordFinish ctx pos exporting (specToken star)
        (specToken kw) (.hit v stop tr)) ⦄ := by
  obtain ⟨rfl, hv, child⟩ := rel
  unfold full.Means at child
  rw [Full.namespaceWordFinish, show (specToken star).span.start = star.span.start.val by rfl, hv]
  refine full.push_node_spec grow h32 ?_ ?_ ?_
  · rw [full.decodeNode, ite_eq_left bounds]
    cases exporting <;> simp [child, Full.Node.inContext, full.fullFlags_project, specSpan]
  · cases exporting <;> rfl
  · cases exporting <;> simpa using tokens

end seedbed_typescript.parser.namespace_word
