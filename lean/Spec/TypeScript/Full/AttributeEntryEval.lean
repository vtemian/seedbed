import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem attributeString_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos attributeString = .hit value stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .stringLiteral ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } ∧
      value = Node.inContext ctx t.span .stringLiteral
        (.derived (.derived (.flag t.flags.braced .nil))) := by
  obtain ⟨t, ht, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  exact ⟨t, hs, hk, rfl, rfl, rfl⟩

theorem attributeValue_hit {src : Read.Input} :
    Doc.eval (owner := .attribute_entry) src.entry src.bytes call ctx pos
      (.choice (.ref .assignment_expression) missingExpression) = .hit value stop tr ↔
      call .assignment_expression ctx pos = .hit value stop tr := by
  rw [Doc.eval_choice, Doc.eval_ref]
  cases call .assignment_expression ctx pos with
  | hit => rfl
  | fail why => cases why <;> simp [choiceReply, missingExpression, Doc.eval_validate_hit]

theorem attributePair_hit {src : Read.Input} {label : Alternative .attribute_entry} {name : Body .attribute_entry Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos (attributePair label name) = .hit value stop tr) :
    ∃ key colon expr q first last, Doc.eval src.entry src.bytes call ctx pos name = .hit key q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok colon ∧ colon.kind = .colon ∧
      call .assignment_expression (ctx.enter .freshAssignment) colon.span.stop = .hit expr stop last ∧
      value = Node.inContext ctx ⟨key.span.start, expr.span.stop⟩ .importAttribute
        (.child key (.child expr .nil)) ∧
      value.children = [key, expr] ∧ value.flags = .ofContext ctx ∧
      tr = ⟨first.tokens ++ (colon :: last.tokens),
        ⟨.attribute_entry, label.val, pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨key, colon, expr⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hn, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, last, ht, hv, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨hs, hk, rfl, rfl⟩ := requiredRight_hit ht
  rw [Doc.eval_within] at hv
  exact ⟨key, colon, expr, q, first, last, hn, hs, hk, attributeValue_hit.mp hv, rfl, rfl, rfl, rfl⟩

theorem attributeEntry_hit (hit : eval src call ctx pos attributeEntry = .hit value stop tr) :
    eval src call ctx pos (attributePair ⟨"name", by decide⟩ (.ref .identifier_or_keyword)) =
      .hit value stop tr ∨
    (eval src call ctx pos (attributePair ⟨"name", by decide⟩ (.ref .identifier_or_keyword)) =
      .fail .miss ∧
      eval src call ctx pos (attributePair ⟨"string", by decide⟩ attributeString) =
        .hit value stop tr) := by
  rw [attributeEntry, eval] at hit
  split at hit
  next miss => exact .inr ⟨miss, hit⟩
  · exact .inl hit

end Spec.TypeScript.Full
