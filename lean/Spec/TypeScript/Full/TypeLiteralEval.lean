import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeMemberEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem typeLiteral_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typeLiteral = .hit value stop tr) :
    ∃ left items q right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      call .type_member_list ctx left.span.stop = .hit items q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .typeLiteral (.many items .nil) ∧
      value.children = items.values ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_literal, "braces", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, q, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  exact ⟨e.left, e.value, q, e.right, inner, hs, hk, hi, ht, hu, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem typeLiteral_run_hit {d : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Read.run grammar src (d + 2) .type_literal ctx pos = .hit value stop tr) :
    ∃ left, ∃ items : Items Node, ∃ q right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      items.span = ⟨left.span.stop, q⟩ ∧ items.trailingComma = false ∧
      Repeated (fun p => Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p typeMemberStep)
        left.span.stop items.values q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .typeLiteral (.many items .nil) ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_literal, "braces", pos, stop⟩ ::
        ⟨.type_member_list, "list", left.span.stop, q⟩ :: inner.marks⟩ := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos typeLiteral = _ at hit
  obtain ⟨left, items, q, right, _, hs, hk, hi, ht, hu, endPos, tree, _, trace⟩ :=
    typeLiteral_hit strict hit
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx left.span.stop typeMemberList = _ at hi
  obtain ⟨span, trailing, _, _, inner, steps, rfl⟩ := typeMemberList_hit hi
  exact ⟨left, items, q, right, inner, hs, hk, span, trailing, steps, ht, hu, endPos, tree, trace⟩

end Spec.TypeScript.Full
