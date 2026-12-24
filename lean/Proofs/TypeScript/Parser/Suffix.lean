import Proofs.TypeScript.Parser.NodeBody
import Proofs.TypeScript.Parser.PostfixForms
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

abbrev SuffixPost (src : Source) (closed : Bool) (base : Node) (s : Parser)
    (r : Outcome Parsed) (out : Parser) (answer : Reply (Node → Node)) : Prop :=
  Post closed (fun p => p.span.stop.val)
    (fun t p f => base.span.stop < p.span.stop.val ∧ NodeRel src t p (f base))
    s r out answer

theorem suffix_node (src : Source) (s : Parser) (span : text.Span) (kind : tree.NodeKind)
    (base : Node) (f : Node → Node) (h32 : U32.max < Usize.max) (hv : s.log.Valid)
    (hlt : base.span.stop < span.stop.val)
    (hd : decodeNode src (decode src s.arena.nodes.val) ⟨span, kind⟩ = some (f base)) :
    s.node span kind ⦃ r out => SuffixPost src false base s r out (.hit f span.stop.val {}) ⦄ := by
  apply WP.spec_mono (Parser.parser_node_spec _ _ _ h32)
  rintro ⟨r, t⟩ (⟨rfl, rfl, hb⟩ | ⟨id, rfl, hi, _, hm, ht, hn⟩)
  · exact ⟨rfl, hv, by simp, by simp, Or.inl hb⟩
  · have ha : s.arena.nodes.val <+: t.arena.nodes.val := by rw [hn]; simp
    have hf : Means src t.arena id (f base) := by
      rw [Means, hn, resolve_push src _ hi]
      exact hd
    exact ⟨hm, ht ▸ hv, ha, by simp [ht], f, {}, rfl,
      ⟨hlt, (decodeNode_span hd).1, hf⟩, by simp [ht]⟩

end seedbed_typescript.parser.postfix
