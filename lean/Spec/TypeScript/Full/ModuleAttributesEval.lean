import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportAttributesEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation} {r : Rule}

theorem moduleAttributeList_hit {label : Alternative r} {keyword : TokenKind}
    {allowed : keyword ∈ [TokenKind.kwWith, .kwAssert]} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (moduleAttributeList label keyword allowed) = .hit value stop tr) :
    ∃ kw left first, ∃ items : Items Node, ∃ right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = keyword ∧ kw.flags = .plain ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal = .ok left ∧ left.kind = .leftBrace ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok first ∧
      items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop (.commaItems (r := r) (.ref .attribute_entry) true true) =
        .hit items items.span.stop inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨kw.span.start, stop⟩ .importAttributes
        (.token keyword allowed (.many items (.flag first.precedingLineBreak .nil))) ∧
      value.children = items.values ∧
      tr = ⟨kw :: left :: (inner.tokens ++ [right]), ⟨r, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨left, ⟨first, items⟩, right⟩⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, hb, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, _, _, _, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp (Doc.eval_cut_hit.mp hb)
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨hrs, hrk, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨_, _, inner, hf, he, rfl⟩ := Doc.eval_seq_hit.mp hi
  obtain ⟨hfs, rfl, rfl⟩ := Doc.peek_hit_iff.mp hf
  have span := (Doc.commaItems_span he).1
  exact ⟨kw, left, first, items, right, inner, hs, kind, plain, hls, hlk, hfs,
    congrArg Span.start span, by simpa [span] using he, by simpa [span] using hrs, hrk, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem attachedAttributes_result {t : Token} (isImport : Bool)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (attachedAttributes (r := r) isImport) =
      if !t.precedingLineBreak || (isImport && t.kind == .kwWith) then
        call .module_attributes ctx pos
      else .fail .miss := by
  rw [attachedAttributes, Doc.eval, Doc.eval, Doc.peek_guard _ hs]
  cases t.precedingLineBreak <;> cases isImport <;> by_cases hw : t.kind = .kwWith <;>
    cases ha : call .module_attributes ctx pos <;> simp [hw, Doc.eval_ref, ha, Derivation.append]

end Spec.TypeScript.Full
