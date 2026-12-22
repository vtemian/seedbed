import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.NamespacePartEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {tr : Derivation} {value : Node}

theorem namespaceSegment_hit
    (hit : run grammar src (d + 2) .namespace_segment ctx pos = .hit value stop tr) :
    ∃ dot word, scan src pos .normal ctx.mode = .ok dot ∧ dot.kind = .dot ∧
      scan src dot.span.stop .normal ctx.mode = .ok word ∧
      NameRole.property.accepts word.kind = true ∧ stop = word.span.stop ∧
      value = Node.inContext ctx word.span .identifier (.derived .nil) ∧
      tr = ⟨[dot, word], [⟨.namespace_segment, "dot", pos, stop⟩,
        ⟨.property_identifier, "name", dot.span.stop, stop⟩]⟩ := by
  change eval src (run grammar src (d + 1)) ctx pos namespaceSegment = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨dot, word, name⟩, h, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, hd, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hd
  obtain ⟨_, _, _, hp, hc, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨hw, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hp).1
  rw [eval_cut_hit, eval_ref, run_property_identifier, hw, nameReply] at hc
  split at hc
  next ok => cases hc; exact ⟨dot, word, hs, hk, hw, ok, rfl, rfl, rfl⟩
  · contradiction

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
    (hit : eval src call ctx pos (namespacePart label keyword) = .hit value stop tr) :
    ∃ kw first rest body inner q p head segments last,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = keyword ∧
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
