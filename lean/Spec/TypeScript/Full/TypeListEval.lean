import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

private theorem opener_hit {src : Read.Input} {t : Token}
    (hit : Doc.eval (owner := .type_arguments_in_expression) src.entry src.bytes call ctx pos
      (.tok .typeDelimiter .less) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t ∧ t.kind = .less ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [Doc.eval] at hit
  split at hit <;> grind

theorem expressionTypeList_hit {src : Read.Input} {args : Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos expressionTypeList = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok left ∧ left.kind = .less ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop .normal = .ok right ∧ right.kind = .greater ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop
        (.commaItems (r := .type_arguments_in_expression) typeListItem true true) =
        .hit args.items args.items.span.stop inner ∧
      (args.items.values = [] → args.items.span.stop = left.span.stop ∧
        args.items.trailingComma = false ∧ inner = {}) ∧
      tr = ⟨left :: (inner.tokens ++ [right]),
        ⟨.type_arguments_in_expression, "list", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := opener_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := Read.normalToken_hit hr
  obtain ⟨hm, empty⟩ := Doc.commaItems_span hi
  refine ⟨rfl, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, rfl, congrArg Span.start hm,
    by simpa [hm] using hi, ?_, by simp [Derivation.append]⟩
  simpa [hm] using fun h => (empty h).2

theorem expressionTypeList_reject {left right : Token} {items : Items Node}
    (hs : scan src pos .typeDelimiter ctx.mode = .ok left) (hk : left.kind = .less)
    (hi : eval src call ctx left.span.stop
      (.commaItems (r := .type_arguments_in_expression) typeListItem true true) =
      .hit items stop tr)
    (ht : scan src stop .normal ctx.mode = .ok right) (hu : right.kind ≠ .greater) :
    eval src call ctx pos expressionTypeList = .fail (.syntaxError stop) ∧
    eval src call ctx pos typeArgumentsInExpression = .fail .miss := by
  have hl : eval (owner := .type_arguments_in_expression) src call ctx pos
      (.tok .typeDelimiter .less) = .hit left left.span.stop { tokens := [left] } := by
    simp [eval, hs, hk]
  have hr : eval (owner := .type_arguments_in_expression) src call ctx stop (tok .greater) =
      .fail .miss := by simp [tok, eval, ht, hu]
  have reject : eval src call ctx pos expressionTypeList = .fail (.syntaxError stop) := by
    rw [expressionTypeList, eval_tag, ite_eq_left (by rfl), eval,
      eval_delimited_missing_right hl hi hr]
    rfl
  exact ⟨reject, by simp only [typeArgumentsInExpression, eval, reject, Failure.speculate]⟩

end Spec.TypeScript.Full
