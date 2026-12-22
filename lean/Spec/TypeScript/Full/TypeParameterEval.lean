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

theorem parameterDefault_hit (hit : eval src call ctx pos parameterDefault = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .equal ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.type_parameter, "default", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, inner, hk, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, ht, rfl, rfl⟩ := normalToken_hit hk
  exact ⟨t, inner, hs, ht, eval_cut_hit.mp hc, rfl⟩

theorem typeParameter_hit (hit : eval src call ctx pos typeParameter = .hit value stop tr) :
    ∃ name bound fallback p q first middle last,
      call .identifier_reference ctx pos = .hit name p first ∧
      eval src call ctx p (opt parameterConstraint) = .hit bound q middle ∧
      eval src call ctx q (opt parameterDefault) = .hit fallback stop last ∧
      value = Node.typeParam ctx name bound fallback stop ∧
      value.children = name :: (bound.toList ++ fallback.toList) ∧
      value.flags = .ofContext ctx ∧
      tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
        ⟨.type_parameter, "plain", pos, p⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨⟨name, bound, fallback, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨p, _, _, hh, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, first, hn, rfl⟩ := eval_tag_hit.mp hh
  obtain ⟨q, middle, _, hb, h, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨_, last, _, hf, he, rfl⟩ := eval_seq_hit.mp h
  rw [eval_here] at he
  cases he
  refine ⟨name, bound, fallback, p, q, first, middle, last, hn, hb, hf, rfl, ?_, rfl,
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
