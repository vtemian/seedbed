import Proofs.TypeScript.Parser.Post
import Proofs.TypeScript.Parser.Identifier
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem Parser.parser_node_hit (src : Source) (s t : Parser) (span : text.Span) (kind : tree.NodeKind)
    (v : Initial.Node) (tr : Derivation) (h32 : U32.max < Usize.max) (hm : t.mode = s.mode)
    (hv : t.log.Valid) (ha : s.arena.nodes.val <+: t.arena.nodes.val)
    (hl : s.log.tokens <+: t.log.tokens)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)
    (hd : decodeNode src (decode src t.arena.nodes.val) ⟨span, kind⟩ = some v) :
    t.node span kind ⦃ r out => NodePost src s r out (.hit v span.stop.val tr) ⦄ := by
  apply WP.spec_mono (Parser.parser_node_spec _ _ _ h32)
  rintro ⟨r, out⟩ (⟨rfl, rfl, hb⟩ | ⟨id, rfl, hi, _, hm', ht', hn⟩)
  · exact ⟨hm, hv, ha, hl, Or.inl hb⟩
  · refine ⟨hm'.trans hm, ht' ▸ hv, ?_, ht' ▸ hl, v, tr, rfl,
      ⟨(decodeNode_span hd).1, ?_⟩, by rw [ht']; exact ht⟩
    · rw [hn]
      exact ha.trans (List.prefix_append ..)
    · rw [Means, hn, resolve_push src _ hi]
      exact hd

theorem Parser.IdentPost.toNode {src : Source} {s t : Parser} {r : Outcome Parsed}
    {ans : Reply Initial.Node} (h : Parser.IdentPost src s r t ans) : NodePost src s r t ans := by
  obtain ⟨hm, hv, hr⟩ := h
  cases r with
  | Err e =>
    cases e with
    | Miss =>
      obtain ⟨rfl, rfl⟩ := hr
      simp [NodePost, Post, hv]
    | Lexical e =>
      obtain ⟨rfl, rfl⟩ := hr
      simp [NodePost, Post, hv]
    | SyntaxError _ | Exhausted => exact False.elim hr
    | TooLarge =>
      rcases hr with ⟨rfl, hl, _⟩ | ⟨ha, hl, x, ht, _⟩
      · exact ⟨rfl, hv, by simp, by simp, Or.inr hl⟩
      · exact ⟨hm, hv, by rw [ha], by rw [ht]; exact List.prefix_append ..,
          Or.inl (by rw [ha]; exact hl)⟩
  | Ok p =>
    obtain ⟨x, ht, hs, rfl, _, hn, hx⟩ := hr
    refine ⟨hm, hv, ?_, ?_, .mk (specSpan p.span) .identifier, ⟨[specToken x], []⟩,
      ?_, ⟨rfl, hx⟩, by simp [ht]⟩
    · rw [hn]
      exact List.prefix_append ..
    · rw [ht]
      exact List.prefix_append ..
    · simp [Parser.identifier, specToken, hs, specSpan]

end seedbed_typescript.parser
