import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.PostfixTypeEval
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

private theorem constraintStart_hit {src : Read.Input}
    (hit : Doc.eval (owner := .type_parameter) src.entry src.bytes call ctx pos
      (.choice typeAhead (.negative expressionStart)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [Doc.eval] at hit
  split at hit
  · rw [Doc.eval_negative] at hit
    simp only [negativeReply] at hit
    split at hit <;> grind
  · exact typeAhead_hit (src := src) hit

theorem parameterConstraint_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos parameterConstraint = .hit value stop tr) :
    ∃ t inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "constrained", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, ⟨⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hk, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit (src := src) strict hk
  obtain ⟨_, _, inner, hg, ha, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨rfl, rfl⟩ := constraintStart_hit (src := src) hg
  exact ⟨t, inner, hs, ht, he, ha, rfl⟩

private theorem negativeTypeAhead_hit {src : Read.Input}
    (hit : Doc.eval (owner := .type_parameter) src.entry src.bytes call ctx pos (.negative typeAhead) = .hit () stop tr) :
    Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := .type_parameter)) = .fail .miss ∧ stop = pos ∧ tr = {} := by
  rw [Doc.eval_negative] at hit
  rw [typeAhead, Doc.eval_choice, Doc.eval_attempt] at hit ⊢
  cases h : Doc.eval src.entry src.bytes call ctx pos (typeStart (r := .type_parameter) (.peek .normal)) with
  | hit => simp [h, attemptReply, choiceReply, negativeReply] at hit
  | fail why =>
    cases why <;> simp [h, attemptReply, choiceReply, Failure.speculate, negativeReply] at hit ⊢
    all_goals
      cases hm : malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode with
      | none => simp [Doc.eval, hm] at hit ⊢; grind
      | some k => cases k <;> simp [Doc.eval, hm] at hit ⊢ <;> grind

private theorem constraintExpression_start {src : Read.Input}
    (hit : Doc.eval src.entry src.bytes call ctx pos (expressionStart (r := .type_parameter)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [expressionStart, Doc.eval] at hit
  split at hit
  · rw [Doc.eval] at hit
    split at hit <;> grind
  · obtain ⟨_, hg, _⟩ := Doc.eval_map_hit.mp hit
    rw [Doc.eval, Doc.eval] at hg
    split at hg <;> grind

theorem expressionConstraint_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos expressionConstraint = .hit value stop tr) :
    ∃ t inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      Doc.eval src.entry src.bytes call ctx t.span.stop (typeAhead (r := .type_parameter)) = .fail .miss ∧
      Doc.eval src.entry src.bytes call ctx t.span.stop (expressionStart (r := .type_parameter)) = .hit () t.span.stop {} ∧
      call .unary_expression ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "expression", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, ⟨⟩, ⟨⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hk, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit (src := src) strict hk
  obtain ⟨_, _, _, hn, hg, rfl⟩ := Doc.eval_seq_hit.mp hc
  obtain ⟨miss, rfl, rfl⟩ := negativeTypeAhead_hit (src := src) hn
  obtain ⟨_, _, _, ha, hv, rfl⟩ := Doc.eval_seq_hit.mp hg
  obtain ⟨rfl, rfl⟩ := constraintExpression_start (src := src) ha
  obtain ⟨⟨_, _, _⟩, hi, rfl⟩ := Doc.eval_map_hit.mp (Doc.eval_cut_hit.mp hv)
  obtain ⟨_, _, _, hfirst, htail, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_validate_hit.mp hi).1
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp hfirst
  obtain ⟨_, inner, _, hu, hlast, rfl⟩ := Doc.eval_seq_hit.mp htail
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp hlast
  rw [Doc.eval] at hu
  split at hu
  · cases (Doc.eval_validate_hit.mp hu).2
  · exact ⟨t, inner, hs, ht, he, miss, ha, hu, by simp [Derivation.append]⟩

theorem typeBound_hit {bound : Sum Node Node}
    (hit : eval src call ctx pos typeBound = .hit bound stop tr) :
    match bound with
    | .inl n => eval src call ctx pos expressionConstraint = .fail .miss ∧
        eval src call ctx pos parameterConstraint = .hit n stop tr
    | .inr n => eval src call ctx pos expressionConstraint = .hit n stop tr := by
  rw [typeBound, eval, eval] at hit
  cases he : eval src call ctx pos expressionConstraint with
  | fail why =>
    cases why <;> simp [he] at hit
    obtain ⟨_, hp, rfl⟩ := eval_map_hit.mp hit
    exact ⟨rfl, hp⟩
  | hit =>
    rw [he] at hit
    cases hit
    rfl

theorem parameterDefault_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos parameterDefault = .hit value stop tr) :
    ∃ t inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .equal ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "default", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, inner, hk, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, ht, rfl, rfl⟩ := Read.normalToken_hit (src := src) hk
  exact ⟨t, inner, hs, ht, Doc.eval_cut_hit.mp hc, rfl⟩

theorem parameterModifiers_hit {mods : Items Node}
    (hit : eval src call ctx pos parameterModifiers = .hit mods stop tr) :
    ∃ lead name inner, scan src pos .normal ctx.mode = .ok lead ∧
      (lead.kind == .kwIn || lead.kind == .kwConst || typeParameterName ctx lead) = true ∧
      call .modifier_list (ctx.enter .typeParameterModifiers) pos = .hit mods stop inner ∧
      scan src stop .normal ctx.mode = .ok name ∧ typeParameterName ctx name = true ∧
      tr = ⟨inner.tokens, ⟨.type_parameter, "modifiers", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _, u⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨q, first, _, hg, ht, rfl⟩ := eval_seq_hit.mp hp
  rw [eval] at hg
  split at hg
  · contradiction
  next _ _ _ hp =>
    split at hg
    · rename_i ok
      cases hg
      obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp hp
      obtain ⟨_, inner, _, hc, hv, rfl⟩ := eval_seq_hit.mp ht
      obtain ⟨he, hn⟩ := eval_validate_hit.mp hv
      obtain ⟨hu, rfl, rfl⟩ := peek_hit_iff.mp he
      exact ⟨t, u, inner, hs, ok, hc, hu, by simpa using hn, by simp [Derivation.append]⟩
    · contradiction

theorem typeParameter_hit (hit : eval src call ctx pos typeParameter = .hit value stop tr) :
    ∃ mods name bound fallback start p q front first middle last,
      eval src call ctx pos (opt parameterModifiers) = .hit mods start front ∧
      call .identifier_reference ctx start = .hit name p first ∧
      eval src call ctx p (opt typeBound) = .hit bound q middle ∧
      eval src call ctx q (opt parameterDefault) = .hit fallback stop last ∧
      value = Node.typeParam ctx mods name bound fallback stop ∧
      value.children = mods.toList.flatMap Items.values ++
        (name :: ((bound.bind Sum.getLeft?).toList ++ fallback.toList ++ (bound.bind Sum.getRight?).toList)) ∧
      value.flags = .ofContext ctx ∧
      tr = front.append ⟨first.tokens ++ middle.tokens ++ last.tokens,
        ⟨.type_parameter, "plain", start, p⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨⟨mods, name, bound, fallback, _⟩, hm, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨start, front, _, hg, hp, rfl⟩ := eval_seq_hit.mp hm
  obtain ⟨p, _, _, hh, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, first, hn, rfl⟩ := eval_tag_hit.mp hh
  obtain ⟨q, middle, _, hb, h, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨_, last, _, hf, he, rfl⟩ := eval_seq_hit.mp h
  rw [eval_here] at he
  cases he
  refine ⟨mods, name, bound, fallback, start, p, q, front, first, middle, last, hg, hn, hb, hf, rfl, ?_, rfl,
    by simp [Derivation.append]⟩
  simp [Node.typeParam, Node.children, Node.inContext, Fields.children]

theorem typeParameters_hit {src : Read.Input} {args : Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos typeParameters = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .less ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop .typeDelimiter = .ok right ∧ right.kind = .greater ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop
        (.commaItems (r := .type_parameters) (.ref .type_parameter) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_parameters, "list", pos, stop⟩ :: inner.marks⟩ :=
  delimitedItems_hit (src := src) (r := .type_parameters) ⟨"list", by decide⟩ (.ref .type_parameter)
    .less typeArgumentClose (typeArgumentClose_hit (src := src)) hit

end Spec.TypeScript.Full
