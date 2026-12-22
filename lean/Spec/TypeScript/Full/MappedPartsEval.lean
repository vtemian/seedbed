import Spec.TypeScript.Full.SignatureEval
import Spec.TypeScript.Full.TypeParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {r : Rule}

theorem expectedTypeKeyword_hit {kind : TokenKind} {t : Token} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (expectedTypeKeyword (r := r) kind) = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = kind ∧ t.flags = .plain ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  obtain ⟨⟨_, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, hk, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, _, rfl, rfl⟩ := signatureDelimiter_hit hd
  exact typeKeyword_hit strict hk

theorem mappedTypeParameter_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos mappedTypeParameter = .hit value stop tr) :
    ∃ name t ty q first last, call .property_identifier ctx pos = .hit name q first ∧
      scan src q .normal ctx.mode = .ok t ∧ t.kind = .kwIn ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit ty stop last ∧
      value = Node.typeParam ctx none name (some (.inl ty)) none stop ∧
      value.span = ⟨name.span.start, stop⟩ ∧ value.children = [name, ty] ∧
      tr = ⟨first.tokens ++ (t :: last.tokens),
        ⟨.mapped_type_parameter, "in", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨name, t, ty, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hn, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, _, _, hk, hr, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hc)
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := expectedTypeKeyword_hit strict hk
  obtain ⟨_, last, _, ht, he, rfl⟩ := eval_seq_hit.mp hr
  rw [eval_here] at he
  cases he
  exact ⟨name, t, ty, q, first, last, hn, hs, kind, plain, ht, rfl, rfl, rfl,
    by simp [Derivation.append]⟩

theorem remap_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos remap = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwAs ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.remap, "as", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, inner, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  exact ⟨t, inner, hs, kind, plain, eval_cut_hit.mp hc, rfl⟩

theorem signedModifier_hit {label : Alternative r} {sign required : TokenKind}
    {kind : Kind} {fields : Fields Node kind.layout} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (signedModifier label sign required kind fields) = .hit value stop tr) :
    ∃ t next, scan src pos .normal ctx.mode = .ok t ∧ t.kind = sign ∧
      scan src t.span.stop .normal ctx.mode = .ok next ∧ next.kind = required ∧
      next.flags = .plain ∧ stop = next.span.stop ∧
      value = Node.inContext ctx t.span kind fields ∧ value.span = t.span ∧
      tr = ⟨[t, next], [⟨r, label.val, pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, next⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  obtain ⟨hn, hu, plain, rfl, rfl⟩ := expectedTypeKeyword_hit strict (eval_cut_hit.mp hc)
  exact ⟨t, next, hs, hk, hn, hu, plain, rfl, rfl, rfl, rfl⟩

end Spec.TypeScript.Full
