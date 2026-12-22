import Spec.TypeScript.Full.ConditionalTypeEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem inferConstraint_optional {t next : Token} (strict : ctx.flags.typeProbe = false)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .kwExtends)
    (plain : t.flags = .plain)
    (bound : call .type (ctx.enter .conditionalBound) t.span.stop = .hit value stop tr)
    (follow : scan src stop .normal ctx.mode = .ok next) :
    eval src call ctx pos (opt inferConstraint) =
      if ctx.flags.allowConditionalType && next.kind == .question then .hit none pos {}
      else .hit (some value) stop
        ⟨t :: tr.tokens, ⟨.infer_type, "constraint", pos, stop⟩ :: tr.marks⟩ := by
  dsimp only [inferConstraint]
  rw [eval_opt, eval_tag, ite_eq_left (by rfl)]
  cases ha : ctx.flags.allowConditionalType <;> by_cases hn : next.kind = .question <;>
    simp [eval, typeKeyword, tok, hs, hk, plain, TokenFlags.plain, conditionalOperand_strict strict,
      bound, follow, ha, hn, markReply, optReply, Derivation.append]

theorem inferConstraint_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos inferConstraint = .hit value stop tr) :
    ∃ t next inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      call .type (ctx.enter .conditionalBound) t.span.stop = .hit value stop inner ∧
      scan src stop .normal ctx.mode = .ok next ∧
      (ctx.flags.allowConditionalType = false ∨ next.kind ≠ .question) ∧
      tr = ⟨t :: inner.tokens, ⟨.infer_type, "constraint", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _, follow⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, ht, h, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, he, rfl, rfl⟩ := typeKeyword_hit strict ht
  obtain ⟨q, inner, _, hc, hg, rfl⟩ := eval_seq_hit.mp h
  rw [eval_cut_hit, conditionalOperand_strict strict] at hc
  cases hn : scan src q .normal ctx.mode with
  | error => simp [eval, hn] at hg
  | ok next =>
    rw [peek_guard _ hn] at hg
    split at hg
    next ok =>
      cases hg
      exact ⟨t, follow, inner, hs, hk, he, hc, hn, by simpa using ok, by simp [Derivation.append]⟩
    · contradiction

private theorem inferName_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos inferName = .hit value stop tr) :
    call .identifier_reference ctx pos = .hit value stop tr := by
  obtain ⟨⟨_, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨q, _, _, hv, hn, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, hq, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
  subst q
  cases hc : call .identifier_reference ctx pos with
  | fail reason => cases reason <;> simp [eval, hc, missingInferName, strict] at hn
  | hit => simpa [eval, hc, Derivation.append] using hn

theorem inferType_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos inferType = .hit value stop tr) :
    ∃ t name q first bound tail, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwInfer ∧
      t.flags = .plain ∧ call .identifier_reference ctx t.span.stop = .hit name q first ∧
      eval src call ctx q (opt inferConstraint) = .hit bound stop tail ∧
      value = Node.infer ctx t.span.start name bound stop ∧
      tr = ⟨t :: (first.tokens ++ tail.tokens),
        ⟨.infer_type, "parameter", pos, q⟩ :: (first.marks ++ tail.marks)⟩ := by
  dsimp only [inferType] at hit
  obtain ⟨⟨⟨t, name⟩, bound, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, _, _, hh, htail, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hh
  obtain ⟨_, _, first, ht, hn, rfl⟩ := eval_seq_hit.mp hm
  obtain ⟨hs, hk, he, rfl, rfl⟩ := typeKeyword_hit strict ht
  obtain ⟨_, tail, _, hb, hend, rfl⟩ := eval_seq_hit.mp htail
  rw [eval_here] at hend
  cases hend
  exact ⟨t, name, q, first, bound, tail, hs, hk, he, inferName_hit strict (eval_cut_hit.mp hn),
    hb, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
