import Spec.TypeScript.Full.PostfixTypeEval
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

private theorem constraintStart_hit
    (hit : eval (owner := .type_parameter) src call ctx pos
      (.choice typeAhead (.negative expressionStart)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [eval] at hit
  split at hit
  · rw [eval_negative] at hit
    simp only [negativeReply] at hit
    split at hit <;> grind
  · exact typeAhead_hit hit

theorem parameterConstraint_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos parameterConstraint = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "constrained", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, ⟨⟩, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, _, inner, hg, ha, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp hc)
  obtain ⟨rfl, rfl⟩ := constraintStart_hit hg
  exact ⟨t, inner, hs, ht, he, ha, rfl⟩

private theorem negativeTypeAhead_hit
    (hit : eval (owner := .type_parameter) src call ctx pos (.negative typeAhead) = .hit () stop tr) :
    eval src call ctx pos (typeAhead (r := .type_parameter)) = .fail .miss ∧ stop = pos ∧ tr = {} := by
  rw [eval_negative] at hit
  rw [typeAhead, eval_choice, eval_attempt] at hit ⊢
  cases h : eval src call ctx pos (typeStart (r := .type_parameter) (.peek .normal)) with
  | hit => simp [h, attemptReply, choiceReply, negativeReply] at hit
  | fail why =>
    cases why <;> simp [h, attemptReply, choiceReply, Failure.speculate, negativeReply] at hit ⊢
    all_goals
      cases hm : malformedToken src pos ctx.mode with
      | none => simp [eval, hm] at hit ⊢; grind
      | some k => cases k <;> simp [eval, hm] at hit ⊢ <;> grind

private theorem constraintExpression_start
    (hit : eval src call ctx pos (expressionStart (r := .type_parameter)) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [expressionStart, eval] at hit
  split at hit
  · rw [eval] at hit
    split at hit <;> grind
  · obtain ⟨_, hg, _⟩ := eval_map_hit.mp hit
    rw [eval, eval] at hg
    split at hg <;> grind

theorem expressionConstraint_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos expressionConstraint = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      eval src call ctx t.span.stop (typeAhead (r := .type_parameter)) = .fail .miss ∧
      eval src call ctx t.span.stop (expressionStart (r := .type_parameter)) = .hit () t.span.stop {} ∧
      call .unary_expression ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "expression", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, ⟨⟩, ⟨⟩, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, _, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, ht, he, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, _, _, hn, hg, rfl⟩ := eval_seq_hit.mp hc
  obtain ⟨miss, rfl, rfl⟩ := negativeTypeAhead_hit hn
  obtain ⟨_, _, _, ha, hv, rfl⟩ := eval_seq_hit.mp hg
  obtain ⟨rfl, rfl⟩ := constraintExpression_start ha
  obtain ⟨⟨_, _, _⟩, hi, rfl⟩ := eval_map_hit.mp (eval_cut_hit.mp hv)
  obtain ⟨_, _, _, hfirst, htail, rfl⟩ := eval_seq_hit.mp (eval_validate_hit.mp hi).1
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp hfirst
  obtain ⟨_, inner, _, hu, hlast, rfl⟩ := eval_seq_hit.mp htail
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp hlast
  rw [eval] at hu
  split at hu
  · cases (eval_validate_hit.mp hu).2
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

theorem parameterDefault_hit (hit : eval src call ctx pos parameterDefault = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .equal ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "default", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, inner, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, ht, rfl, rfl⟩ := normalToken_hit hk
  exact ⟨t, inner, hs, ht, eval_cut_hit.mp hc, rfl⟩

theorem parameterModifiers_hit {mods : Items Node}
    (hit : eval src call ctx pos parameterModifiers = .hit mods stop tr) :
    ∃ lead name inner, scan src pos .normal ctx.mode = .ok lead ∧
      (lead.kind == .kwIn || lead.kind == .kwConst || typeParameterName ctx lead) = true ∧
      call .modifier_list ctx pos = .hit mods stop inner ∧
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

theorem typeParameters_hit {args : Delimited}
    (hit : eval src call ctx pos typeParameters = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      scan src pos .normal ctx.mode = .ok left ∧ left.kind = .less ∧
      scan src args.items.span.stop .typeDelimiter ctx.mode = .ok right ∧ right.kind = .greater ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop
        (.commaItems (r := .type_parameters) (.ref .type_parameter) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.type_parameters, "list", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := typeArgumentClose_hit hr
  have hm := (commaItems_span hi).1
  exact ⟨rfl, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, rfl, congrArg Span.start hm,
    by simpa [hm] using hi, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
