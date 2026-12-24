import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParameterEval
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem jsdocVariadic_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsdocVariadic = .hit value stop tr) :
    ∃ dots ty inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dots ∧ dots.kind = .ellipsis ∧
      call .type_or_predicate ctx dots.span.stop = .hit ty stop inner ∧
      value = Node.inContext ctx ⟨dots.span.start, ty.span.stop⟩ .jSDocVariadicType (.child ty .nil) ∧
      tr = ⟨dots :: inner.tokens, ⟨.jsdoc_parameter_type, "variadic", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨dots, ty⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, inner, hd, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hd
  exact ⟨dots, ty, inner, hs, hk, Doc.eval_cut_hit.mp hc, rfl, rfl⟩

theorem jsdocTypedParameter_hit {src : Read.Input}
    (hit : Doc.eval src.entry src.bytes call ctx pos jsdocTypedParameter = .hit value stop tr) :
    ∃ ty q first,
      (Doc.eval src.entry src.bytes call ctx pos jsdocVariadic = .hit ty q first ∨
        (Doc.eval src.entry src.bytes call ctx pos jsdocVariadic = .fail .miss ∧
         Doc.eval (owner := .jsdoc_parameter_type) src.entry src.bytes call ctx pos (.look (tok .kwModule)) = .fail .miss ∧
         ∃ inner, call .type_or_predicate ctx pos = .hit ty q inner ∧
           first = { inner with marks := ⟨.jsdoc_parameter_type, "type", pos, q⟩ :: inner.marks })) ∧
      ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok t ∧
        if t.kind = .equal then
          value = Node.inContext ctx ⟨ty.span.start, t.span.stop⟩ .jSDocOptionalType (.child ty .nil) ∧
          stop = t.span.stop ∧
          tr = first.append ⟨[t], [⟨.jsdoc_parameter_type, "optional", q, stop⟩]⟩
        else value = ty ∧ stop = q ∧ tr = first := by
  simp only [jsdocTypedParameter] at hit
  obtain ⟨⟨ty, eq⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, first, _, hh, ho, rfl⟩ := Doc.eval_seq_hit.mp hp
  refine ⟨ty, q, first, ?_, ?_⟩
  · rw [Doc.eval] at hh
    split at hh
    next miss =>
      obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hh
      obtain ⟨⟨⟨⟩, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hm
      obtain ⟨p, ts, inner, hn, hc, rfl⟩ := Doc.eval_seq_hit.mp h
      have bounds : p = pos ∧ ts = {} := by
        rw [Doc.eval_negative] at hn
        simp only [negativeReply] at hn
        split at hn <;> grind
      obtain ⟨rfl, rfl⟩ := bounds
      exact .inr ⟨miss, (Doc.negative_iff _ _ _ _ _).mp hn, inner, hc, rfl⟩
    · exact .inl hh
  · cases eq with
    | none =>
      obtain ⟨miss, rfl, rfl⟩ := Doc.eval_opt_none.mp ho
      rw [Doc.eval_tag, ite_eq_left (by rfl)] at miss
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
      | error => simp [Doc.eval, tok, hs, markReply] at miss
      | ok t =>
        have hk : t.kind ≠ .equal := by
          intro he
          simp [Doc.eval, tok, hs, he, markReply] at miss
        exact ⟨t, rfl, by simp [hk, Node.jsdocOptional, Derivation.append]⟩
    | some t =>
      obtain ⟨_, _, ht, rfl⟩ := Doc.eval_tag_hit.mp (Doc.eval_opt_some.mp ho)
      obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
      exact ⟨t, hs, by rw [ite_eq_left hk]; exact ⟨rfl, rfl, rfl⟩⟩

theorem Node.jsdocParameter_fields (name : Option Node) (ty : Node) :
    (Node.jsdocParameter ctx name ty).parameterName? = name ∧
      (Node.jsdocParameter ctx name ty).children = name.toList ++ [ty] := by
  exact ⟨rfl, by simp [Node.jsdocParameter, Node.inContext, Node.children, Fields.children]⟩

theorem Node.jsdocParameter_optional (name : Option Node) (ty : Node) :
    (Node.jsdocParameter ctx name ty).endsWithOptionalType = (ty.kind == .jSDocOptionalType) := rfl

theorem jsdocListItem_no_prefetch
    (skip : ctx.flags.inJSDoc = true ∨ value.endsWithOptionalType = true)
    (hit : call .jsdoc_parameter ctx pos = .hit value stop tr) :
    eval src call ctx pos jsdocListItem = .hit value stop tr := by
  apply eval_map_hit.mpr
  refine ⟨(value, none), eval_suffix_none.mpr ⟨hit, .inl ?_⟩, rfl⟩
  rcases skip with h | h <;> simp [h]

theorem jsdocItems_end {items : Items Node} {last : Node}
    (h : items.trailingComma = false) (hl : items.values.getLast? = some last) :
    (jsdocItems items).span = ⟨items.span.start, last.span.stop⟩ := by
  simp [jsdocItems, h, hl]

theorem jsdocNamed_hit {src : Read.Input} {label : Alternative .jsdoc_parameter} {kind : TokenKind}
    (hit : Doc.eval src.entry src.bytes call ctx pos (jsdocNamed label kind) = .hit value stop tr) :
    ∃ t colon ty inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok colon ∧ colon.kind = .colon ∧
      call .jsdoc_parameter_type ctx colon.span.stop = .hit ty stop inner ∧
      value = Node.jsdocParameter ctx (some (Node.inContext ctx t.span .identifier (.derived .nil))) ty ∧
      tr = ⟨t :: colon :: inner.tokens, ⟨.jsdoc_parameter, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, colon, ty⟩, h, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  obtain ⟨_, _, inner, hl, hy, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  exact ⟨t, colon, ty, inner, hs, hk, hls, hlk, hy, rfl, rfl⟩

end Spec.TypeScript.Full
