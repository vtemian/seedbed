import Proofs.TypeScript.Parser.Meaning
import Spec.TypeScript.Checks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript seedbed_typescript.parser

theorem attribute_name_spec (src : Slice U8) {a : tree.Arena} {id : tree.NodeId}
    {attr : Initial.Node} (h : Means (specSource src) a id attr) :
    attribute_name src a id ⦃ r => ∃ k : Option text.Span, r = .Ok k ∧
      k.map specSpan = Initial.attributeName attr ∧
      ∀ s, k = some s → (s.start.val ≤ s.stop.val ∧ s.stop.val ≤ (specSource src).length) ⦄ := by
  unfold attribute_name
  step with Means.read h as ⟨o, n, ho, _, _, _, hd⟩
  subst o
  obtain ⟨span, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  · obtain ⟨shape, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
    cases kind <;> simp [decodeKind, Option.bind_eq_some_iff] at hk
    case JsxAttribute =>
      obtain ⟨key, hkey, _, _, rfl⟩ := hk
      have hm := (resolve_child hkey).2
      step with Means.read hm as ⟨r, node, hr, hs, hlo, hhi, _⟩
      rw [hs] at hlo hhi
      simp [specSpan, specSource] at hlo hhi
      have hl : ¬ node.span.start > node.span.stop := by scalar_tac
      have hu : ¬ node.span.stop > src.len := by scalar_tac
      simp [hr, hl, hu, Initial.attributeName, Initial.Node.kind, hs, hlo, hhi, specSource]
    all_goals
      repeat obtain ⟨_, _, hk⟩ := hk
      simp [Initial.attributeName, Initial.Node.kind]
  · contradiction

end seedbed_typescript.check
