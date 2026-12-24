import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxIdentifier_hit {src : Read.Input} {r} {t : Token}
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxIdentifier = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok t ∧ NameRole.property.accepts t.kind = true ∧
      t.flags.fixed = false ∧ t.flags.braced = false ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [jsxIdentifier, Doc.eval] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk =>
      split at hit
      · contradiction
      next plain =>
        cases hit
        simp [jsxEscape] at plain
        exact ⟨hs, hk.1, plain.1, plain.2, rfl, rfl⟩
    · contradiction

theorem jsxNamespacedName_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxNamespacedName = .hit value stop tr) :
    ∃ ns colon name, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok ns ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ns.span.stop .normal = .ok colon ∧ colon.kind = .colon ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes colon.span.stop .jsxTag = .ok name ∧ stop = name.span.stop ∧
      value = Node.inContext ctx ⟨ns.span.start, name.span.stop⟩ .jsxNamespacedName
        (.child (.jsxIdentifier ctx ns) (.child (.jsxIdentifier ctx name) .nil)) ∧
      tr = ⟨[ns, colon, name], [⟨.jsx_namespaced_name, "colon", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨ns, colon, _, name⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hns, tail, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, _, _, _, rfl, rfl⟩ := jsxIdentifier_hit hns
  obtain ⟨_, _, _, hc, hr, rfl⟩ := Doc.eval_seq_hit.mp tail
  obtain ⟨hd, hk, rfl, rfl⟩ := Read.normalToken_hit hc
  obtain ⟨_, _, _, hp, hn, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hr)
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hp).1
  obtain ⟨ht, _, _, _, rfl, rfl⟩ := jsxIdentifier_hit hn
  exact ⟨ns, colon, name, hs, hd, hk, ht, rfl, rfl, rfl⟩

theorem jsxMemberPart_hit (hit : eval src call ctx pos jsxMemberPart = .hit value stop tr) :
    value.kind ≠ .privateIdentifier ∧ ∃ dot word inner,
      scan src pos .normal ctx.mode = .ok dot ∧ dot.kind = .dot ∧
      scan src dot.span.stop .normal ctx.mode = .ok word ∧
      word.flags.fixed = false ∧ word.flags.braced = false ∧
      call .property_access ctx dot.span.stop = .hit value stop inner ∧
      tr = ⟨dot :: inner.tokens, inner.marks⟩ := by
  obtain ⟨⟨dot, word, n⟩, h, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, tail, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hd
  obtain ⟨_, _, inner, hp, hn, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp tail)
  obtain ⟨peek, check⟩ := eval_validate_hit.mp hp
  obtain ⟨hw, rfl, rfl⟩ := peek_hit_iff.mp peek
  obtain ⟨ha, publicName⟩ := eval_validate_hit.mp hn
  simp at publicName check
  exact ⟨publicName, dot, word, inner, hs, hk, hw, check.1.1, check.1.2, ha,
    by simp [Derivation.append]⟩

theorem Read.jsxMemberPart_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxMemberPart = .hit value stop tr) :
    value.kind ≠ .privateIdentifier ∧ ∃ dot word inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot ∧ dot.kind = .dot ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal = .ok word ∧
      word.flags.fixed = false ∧ word.flags.braced = false ∧
      call .property_access ctx dot.span.stop = .hit value stop inner ∧
      tr = ⟨dot :: inner.tokens, inner.marks⟩ := by
  obtain ⟨⟨dot, word, n⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, tail, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hd
  obtain ⟨_, _, inner, hp, hn, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp tail)
  obtain ⟨peek, check⟩ := Doc.eval_validate_hit.mp hp
  obtain ⟨hw, rfl, rfl⟩ := Doc.peek_hit_iff.mp peek
  obtain ⟨ha, publicName⟩ := Doc.eval_validate_hit.mp hn
  simp at publicName check
  exact ⟨publicName, dot, word, inner, hs, hk, hw, check.1.1, check.1.2, ha,
    by simp [Derivation.append]⟩

end Spec.TypeScript.Full
