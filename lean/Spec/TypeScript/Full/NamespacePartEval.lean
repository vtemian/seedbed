import Spec.TypeScript.Fold
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

theorem namespacePart_hit {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
    {value : Node} {tr : Derivation} {label : Alternative .namespace_body} {keyword : TokenKind}
    (hit : eval src call ctx pos (namespacePart label keyword) = .hit value stop tr) :
    ∃ (kw : Token) (first : Node) (rest : List Node) (body : Node),
      value = Node.moduleNode ⟨kw.span.start, body.span.stop⟩
        { Flags.ofContext ctx with namespaceKeyword := keyword == .kwNamespace } first
        (some (rest.foldr (Node.namespaceSegment ctx (keyword == .kwNamespace)) body)) ∧
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = keyword ∧
      ∃ q p head segments last,
        call .identifier_reference ctx kw.span.stop = .hit first q head ∧
        Repeated (call .namespace_segment ctx) q rest p segments ∧
        call .module_block ctx p = .hit body stop last := by
  obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, first, rest, body⟩, hp, eq⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, _⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, _⟩ := normalToken_hit (eval_validate_hit.mp hk).1
  refine ⟨kw, first, rest, body, eq, hs, kind, ?_⟩
  obtain ⟨q, _, _, hn, hr, _⟩ := eval_seq_hit.mp ht
  obtain ⟨p, segments, _, hd, hb, _⟩ := eval_seq_hit.mp hr
  obtain ⟨_, steps⟩ := eval_many_hit.mp hd
  obtain ⟨⟨_, _⟩, blockPair, rfl⟩ := eval_map_hit.mp hb
  obtain ⟨_, _, last, hl, blockHit, _⟩ := eval_seq_hit.mp blockPair
  obtain ⟨_, rfl, _⟩ := peek_hit_iff.mp (eval_validate_hit.mp hl).1
  obtain ⟨⟨_, _⟩, namePair, rfl⟩ := eval_map_hit.mp hn
  obtain ⟨_, _, head, hc, nameHit, _⟩ := eval_seq_hit.mp namePair
  obtain ⟨guardHit, _⟩ := eval_validate_hit.mp hc
  cases hscan : scan src kw.span.stop .normal ctx.mode with
  | error => simp [eval, hscan] at guardHit
  | ok t =>
    rw [peek_guard _ hscan] at guardHit
    split at guardHit
    · cases guardHit
      exact ⟨q, _, head, segments, last,
        eval_cut_hit.mp nameHit, steps, eval_cut_hit.mp blockHit⟩
    · contradiction

end Spec.TypeScript.Full
