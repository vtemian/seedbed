import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem attributeClause_hit {label : Alternative .import_attributes} {keyword : TokenKind}
    {allowed : keyword ∈ [TokenKind.kwWith, .kwAssert]} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (attributeClause label keyword allowed) = .hit value stop tr) :
    ∃ kw colon left first, ∃ items : Items Node, ∃ right inner,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = keyword ∧ kw.flags = .plain ∧
      scan src kw.span.stop .normal ctx.mode = .ok colon ∧ colon.kind = .colon ∧
      scan src colon.span.stop .normal ctx.mode = .ok left ∧ left.kind = .leftBrace ∧
      scan src left.span.stop .normal ctx.mode = .ok first ∧
      items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop
        (.commaItems (r := .import_attributes) (.ref .attribute_entry) true true) =
        .hit items items.span.stop inner ∧
      scan src items.span.stop .normal ctx.mode = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .importAttributes
        (.token keyword allowed (.many items (.flag first.precedingLineBreak .nil))) ∧
      value.children = items.values ∧
      tr = ⟨kw :: colon :: left :: (inner.tokens ++ [right]),
        ⟨.import_attributes, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, colon, ⟨left, ⟨first, items⟩, right⟩⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, _, _, ht, hb, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hc)
  obtain ⟨hts, htk, rfl, rfl⟩ := requiredRight_hit ht
  obtain ⟨_, _, _, _, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp hb
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨hrs, hrk, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨_, _, inner, hf, he, rfl⟩ := eval_seq_hit.mp hi
  obtain ⟨hfs, rfl, rfl⟩ := peek_hit_iff.mp hf
  have span := (commaItems_span he).1
  exact ⟨kw, colon, left, first, items, right, inner, hs, kind, plain, hts, htk, hls, hlk, hfs,
    congrArg Span.start span, by simpa [span] using he, by simpa [span] using hrs, hrk, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem importAttributes_hit (hit : eval src call ctx pos importAttributes = .hit value stop tr) :
    eval src call ctx pos (attributeClause ⟨"with_colon", by decide⟩ .kwWith (by decide)) =
      .hit value stop tr ∨
    eval src call ctx pos (attributeClause ⟨"assert_colon", by decide⟩ .kwAssert (by decide)) =
      .hit value stop tr := by
  rw [importAttributes, eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem importTypeAttributes_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos importTypeAttributes = .hit value stop tr) :
    ∃ comma left kw p trailing q right first last,
      scan src pos .normal ctx.mode = .ok comma ∧ comma.kind = .comma ∧
      scan src comma.span.stop .normal ctx.mode = .ok left ∧ left.kind = .leftBrace ∧
      scan src left.span.stop .normal ctx.mode = .ok kw ∧ (kw.kind = .kwWith ∨ kw.kind = .kwAssert) ∧
      call .import_attributes ctx left.span.stop = .hit value p first ∧
      eval src call ctx p (opt (r := .import_type_attributes) (tok .comma)) = .hit trailing q last ∧
      scan src q .normal ctx.mode = .ok right ∧ right.kind = .rightBrace ∧ stop = right.span.stop ∧
      tr = ⟨comma :: left :: (first.tokens ++ last.tokens ++ [right]),
        ⟨.import_type_attributes, "options", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨comma, ⟨left, _, right⟩⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, hc, hb, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hc
  obtain ⟨_, q, _, _, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp (eval_cut_hit.mp hb)
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨hrs, hrk, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨⟨kw, attrs, trailing⟩, ha, rfl⟩ := eval_map_hit.mp hi
  obtain ⟨_, _, _, hv, ht, rfl⟩ := eval_seq_hit.mp ha
  obtain ⟨hf, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨hkw, rfl, rfl⟩ := peek_hit_iff.mp hf
  obtain ⟨p, first, last, hargs, hcomma, rfl⟩ := eval_seq_hit.mp ht
  have keyword : kw.kind = .kwWith ∨ kw.kind = .kwAssert := by
    by_cases h : kw.kind = .kwWith
    · exact .inl h
    · exact .inr (by simpa [h] using valid)
  exact ⟨comma, left, kw, p, trailing, q, right, first, last, hs, hk, hls, hlk, hkw,
    keyword, hargs, hcomma, hrs, hrk, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
