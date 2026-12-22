import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxIdentifier_hit {r} {t : Token}
    (hit : eval (owner := r) src call ctx pos jsxIdentifier = .hit t stop tr) :
    scan src pos .jsxTag ctx.mode = .ok t ∧ NameRole.property.accepts t.kind = true ∧
      t.flags.fixed = false ∧ t.flags.braced = false ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [jsxIdentifier, eval] at hit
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

theorem jsxNamespacedName_hit (hit : eval src call ctx pos jsxNamespacedName = .hit value stop tr) :
    ∃ ns colon name, scan src pos .jsxTag ctx.mode = .ok ns ∧
      scan src ns.span.stop .normal ctx.mode = .ok colon ∧ colon.kind = .colon ∧
      scan src colon.span.stop .jsxTag ctx.mode = .ok name ∧ stop = name.span.stop ∧
      value = Node.inContext ctx ⟨ns.span.start, name.span.stop⟩ .jsxNamespacedName
        (.child (.jsxIdentifier ctx ns) (.child (.jsxIdentifier ctx name) .nil)) ∧
      tr = ⟨[ns, colon, name], [⟨.jsx_namespaced_name, "colon", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨ns, colon, _, name⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hns, tail, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨hs, _, _, _, rfl, rfl⟩ := jsxIdentifier_hit hns
  obtain ⟨_, _, _, hc, hr, rfl⟩ := eval_seq_hit.mp tail
  obtain ⟨hd, hk, rfl, rfl⟩ := normalToken_hit hc
  obtain ⟨_, _, _, hp, hn, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hr)
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hp).1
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

end Spec.TypeScript.Full
