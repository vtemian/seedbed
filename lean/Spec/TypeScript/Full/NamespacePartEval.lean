import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Fold
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

theorem namespacePart_hit {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
    {value : Node} {tr : Derivation} {label : Alternative .namespace_body} {keyword : TokenKind}
    (hit : Doc.eval src.entry src.bytes call ctx pos (namespacePart label keyword) = .hit value stop tr) :
    ∃ (kw : Token) (first : Node) (rest : List Node) (body : Node),
      value = Node.moduleNode ⟨kw.span.start, body.span.stop⟩
        { Flags.ofContext ctx with namespaceKeyword := keyword == .kwNamespace } first
        (some (rest.foldr (Node.namespaceSegment ctx (keyword == .kwNamespace)) body)) ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = keyword ∧
      ∃ q p head segments last,
        call .identifier_reference ctx kw.span.stop = .hit first q head ∧
        Repeated (call .namespace_segment ctx) q rest p segments ∧
        call .module_block ctx p = .hit body stop last := by
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, first, rest, body⟩, hp, eq⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, _⟩ := Read.normalToken_hit (Doc.eval_validate_hit.mp hk).1
  refine ⟨kw, first, rest, body, eq, hs, kind, ?_⟩
  obtain ⟨q, _, _, hn, hr, _⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨p, segments, _, hd, hb, _⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨_, steps⟩ := Doc.eval_many_hit.mp hd
  obtain ⟨⟨_, _⟩, blockPair, rfl⟩ := Doc.eval_map_hit.mp hb
  obtain ⟨_, _, last, hl, blockHit, _⟩ := Doc.eval_seq_hit.mp blockPair
  obtain ⟨_, rfl, _⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hl).1
  obtain ⟨⟨_, _⟩, namePair, rfl⟩ := Doc.eval_map_hit.mp hn
  obtain ⟨_, _, head, hc, nameHit, _⟩ := Doc.eval_seq_hit.mp namePair
  obtain ⟨guardHit, _⟩ := Doc.eval_validate_hit.mp hc
  cases hscan : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
  | error => simp [Doc.eval, hscan] at guardHit
  | ok t =>
    rw [Doc.peek_guard _ hscan] at guardHit
    split at guardHit
    · cases guardHit
      exact ⟨q, _, head, segments, last,
        Doc.eval_cut_hit.mp nameHit, steps, Doc.eval_cut_hit.mp blockHit⟩
    · contradiction

end Spec.TypeScript.Full
