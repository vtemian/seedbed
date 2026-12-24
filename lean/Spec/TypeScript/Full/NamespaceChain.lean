import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.NamespacePartEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {tr : Derivation} {value : Node}

theorem namespaceSegment_hit
    (hit : Read.run grammar src (d + 3) .namespace_segment ctx pos = .hit value stop tr) :
    ∃ dot word, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot ∧ dot.kind = .dot ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal = .ok word ∧
      propertyWord word = true ∧ stop = word.span.stop ∧
      value = Node.inContext ctx word.span .identifier (.derived .nil) ∧
      tr = ⟨[dot, word], ⟨.namespace_segment, "dot", pos, stop⟩ ::
        (if word.kind = .privateIdentifier then [⟨.identifier_or_keyword, "hash", dot.span.stop, stop⟩]
         else [⟨.identifier_or_keyword, "name", dot.span.stop, stop⟩,
           ⟨.property_identifier, "name", dot.span.stop, stop⟩])⟩ := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos namespaceSegment = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨dot, word, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hd, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hd
  obtain ⟨_, _, suffix, hp, hc, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨hw, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hp).1
  rw [Doc.eval_cut_hit, Doc.eval_ref] at hc
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx dot.span.stop identifierOrKeyword =
    .hit value stop suffix at hc
  rw [identifierOrKeyword, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Read.run_property_identifier, hw, nameReply] at hc
  by_cases ok : NameRole.property.accepts word.kind = true
  · have notHash : word.kind ≠ .privateIdentifier := by
      intro eq
      rw [eq] at ok
      have reject : NameRole.property.accepts .privateIdentifier ≠ true := by decide +kernel
      exact reject ok
    simp only [ite_eq_left ok, markReply, choiceReply] at hc
    cases hc
    exact ⟨dot, word, hs, hk, hw, by simp [propertyWord, ok], rfl, rfl,
      by simp [notHash, Derivation.append]⟩
  · simp only [ite_eq_right ok, markReply, choiceReply] at hc
    obtain ⟨_, _, hash, rfl⟩ := Doc.eval_tag_hit.mp hc
    obtain ⟨_, read, rfl⟩ := Doc.eval_mapWithContext_hit.mp hash
    obtain ⟨scanned, kind, rfl, rfl⟩ := Read.normalToken_hit read
    rw [hw] at scanned
    cases scanned
    exact ⟨dot, _, hs, hk, hw, by simp [propertyWord, kind], rfl, rfl,
      by simp [kind, Derivation.append]⟩

def NamespaceChain (ctx : Context) (ns : Bool) (block : Node) : List Node → Node → Prop
  | [], n => n = block
  | name :: more, n =>
    n.kind = .moduleDeclaration ∧ n.span = ⟨name.span.start, block.span.stop⟩ ∧
    n.flags = { Flags.ofContext ctx with namespaceKeyword := ns, nestedNamespace := true } ∧
    ∃ inner, n.children = [name, inner] ∧ NamespaceChain ctx ns block more inner

theorem NamespaceChain.same_stop {ns : Bool} {block n : Node} {names : List Node}
    (chain : NamespaceChain ctx ns block names n) : n.span.stop = block.span.stop := by
  cases names with
  | nil => rw [NamespaceChain] at chain; rw [chain]
  | cons name more => rw [NamespaceChain] at chain; rw [chain.2.1]

theorem namespaceChain_fold (ctx : Context) (ns : Bool) (names : List Node) (block : Node) :
    NamespaceChain ctx ns block names (names.foldr (Node.namespaceSegment ctx ns) block) := by
  induction names with
  | nil => rfl
  | cons name more ih =>
    rw [List.foldr_cons, NamespaceChain]
    refine ⟨rfl, ?_, rfl, _, rfl, ih⟩
    exact congrArg (Span.mk name.span.start) ih.same_stop

theorem namespacePart_chain {label : Alternative .namespace_body} {keyword : TokenKind}
    (hit : Doc.eval src.entry src.bytes call ctx pos (namespacePart label keyword) = .hit value stop tr) :
    ∃ kw first rest body inner q p head segments last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = keyword ∧
      call .identifier_reference ctx kw.span.stop = .hit first q head ∧
      Repeated (call .namespace_segment ctx) q rest p segments ∧
      call .module_block ctx p = .hit body stop last ∧
      value.kind = .moduleDeclaration ∧ value.span = ⟨kw.span.start, body.span.stop⟩ ∧
      value.flags = { Flags.ofContext ctx with namespaceKeyword := keyword == .kwNamespace } ∧
      value.children = [first, inner] ∧ NamespaceChain ctx (keyword == .kwNamespace) body rest inner := by
  obtain ⟨kw, first, rest, body, rfl, hs, hk, q, p, head, segments, last, hn, hr, hb⟩ :=
    namespacePart_hit hit
  exact ⟨kw, first, rest, body, _, q, p, head, segments, last, hs, hk, hn, hr, hb, rfl, rfl, rfl,
    rfl, namespaceChain_fold ctx _ rest body⟩

end Spec.TypeScript.Full
