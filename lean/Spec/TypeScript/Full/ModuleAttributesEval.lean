import Spec.TypeScript.Full.ImportAttributesEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation} {r : Rule}

theorem moduleAttributeList_hit {label : Alternative r} {keyword : TokenKind}
    {allowed : keyword ∈ [TokenKind.kwWith, .kwAssert]} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (moduleAttributeList label keyword allowed) = .hit value stop tr) :
    ∃ kw left first, ∃ items : Items Node, ∃ right inner,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = keyword ∧ kw.flags = .plain ∧
      scan src kw.span.stop .normal ctx.mode = .ok left ∧ left.kind = .leftBrace ∧
      scan src left.span.stop .normal ctx.mode = .ok first ∧
      items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop (.commaItems (r := r) (.ref .attribute_entry) true true) =
        .hit items items.span.stop inner ∧
      scan src items.span.stop .normal ctx.mode = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨kw.span.start, stop⟩ .importAttributes
        (.token keyword allowed (.many items (.flag first.precedingLineBreak .nil))) ∧
      value.children = items.values ∧
      tr = ⟨kw :: left :: (inner.tokens ++ [right]), ⟨r, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨left, ⟨first, items⟩, right⟩⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, hb, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, _, _, _, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp (eval_cut_hit.mp hb)
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨hrs, hrk, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨_, _, inner, hf, he, rfl⟩ := eval_seq_hit.mp hi
  obtain ⟨hfs, rfl, rfl⟩ := peek_hit_iff.mp hf
  have span := (commaItems_span he).1
  exact ⟨kw, left, first, items, right, inner, hs, kind, plain, hls, hlk, hfs,
    congrArg Span.start span, by simpa [span] using he, by simpa [span] using hrs, hrk, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem attachedAttributes_result {t : Token} (isImport : Bool)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (attachedAttributes (r := r) isImport) =
      if !t.precedingLineBreak || (isImport && t.kind == .kwWith) then
        call .module_attributes ctx pos
      else .fail .miss := by
  rw [attachedAttributes, eval, eval, peek_guard _ hs]
  cases t.precedingLineBreak <;> cases isImport <;> by_cases hw : t.kind = .kwWith <;>
    cases ha : call .module_attributes ctx pos <;> simp [hw, eval_ref, ha, Derivation.append]

end Spec.TypeScript.Full
