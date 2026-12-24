import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval
import Spec.TypeScript.Full.TypeParameterEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {r : Rule}

theorem expectedTypeKeyword_hit {kind : TokenKind} {t : Token} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (expectedTypeKeyword (r := r) kind) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ t.flags = .plain ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  obtain ⟨⟨_, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, hk, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, rfl, rfl⟩ := signatureDelimiter_hit hd
  exact typeKeyword_hit strict hk

theorem mappedTypeParameter_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos mappedTypeParameter = .hit value stop tr) :
    ∃ name t ty q first last, call .property_identifier ctx pos = .hit name q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok t ∧ t.kind = .kwIn ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit ty stop last ∧
      value = Node.typeParam ctx none name (some (.inl ty)) none stop ∧
      value.span = ⟨name.span.start, stop⟩ ∧ value.children = [name, ty] ∧
      tr = ⟨first.tokens ++ (t :: last.tokens),
        ⟨.mapped_type_parameter, "in", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨name, t, ty, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hn, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hk, hr, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := expectedTypeKeyword_hit strict hk
  obtain ⟨_, last, _, ht, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  rw [Doc.eval_here] at he
  cases he
  exact ⟨name, t, ty, q, first, last, hn, hs, kind, plain, ht, rfl, rfl, rfl,
    by simp [Derivation.append]⟩

theorem remap_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos remap = .hit value stop tr) :
    ∃ t inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwAs ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.remap, "as", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, inner, hk, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  exact ⟨t, inner, hs, kind, plain, Doc.eval_cut_hit.mp hc, rfl⟩

theorem signedModifier_hit {label : Alternative r} {sign required : TokenKind}
    {kind : Kind} {fields : Fields Node kind.layout} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (signedModifier label sign required kind fields) = .hit value stop tr) :
    ∃ t next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = sign ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧ next.kind = required ∧
      next.flags = .plain ∧ stop = next.span.stop ∧
      value = Node.inContext ctx t.span kind fields ∧ value.span = t.span ∧
      tr = ⟨[t, next], [⟨r, label.val, pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, next⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  obtain ⟨hn, hu, plain, rfl, rfl⟩ := expectedTypeKeyword_hit strict (Doc.eval_cut_hit.mp hc)
  exact ⟨t, next, hs, hk, hn, hu, plain, rfl, rfl, rfl, rfl⟩

end Spec.TypeScript.Full
