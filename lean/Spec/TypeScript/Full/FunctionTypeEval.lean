import Spec.TypeScript.Full.ConstructorTypeEval
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem functionParameterName_result {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos functionParameterName =
      if t.kind = .kwThis then .hit () t.span.stop { tokens := [t] }
      else match call .binding_name ctx pos with
        | .fail why => .fail why
        | .hit n p trace => if completeParameterName ctx n then .hit () p trace else .fail .miss := by
  by_cases hk : t.kind = .kwThis
  · simp [functionParameterName, eval, tok, hs, hk]
  · cases h : call .binding_name ctx pos with
    | fail => simp [functionParameterName, eval, tok, hs, hk, h]
    | hit n p trace =>
      cases hc : completeParameterName ctx n <;> simp [functionParameterName, eval, tok, hs, hk, h, hc]

theorem functionParameterName_miss (d : Nat) {t : Token} (hs : scan src pos .normal ctx.mode = .ok t)
    (skip : t.kind = .at ∨ t.kind = .ellipsis) :
    eval src (run grammar src (d+2)) ctx pos functionParameterName = .fail .miss := by
  have ha : run grammar src (d+1) .array_binding_pattern ctx pos = .fail .miss := by
    change eval src (run grammar src d) ctx pos arrayBindingPattern = _
    rw [arrayBindingPattern, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
      eval_delimited_missing_left]
    · rfl
    · rcases skip with h | h <;> simp [tok, eval, hs, h]
  have ho : run grammar src (d+1) .object_binding_pattern ctx pos = .fail .miss := by
    change eval src (run grammar src d) ctx pos objectBindingPattern = _
    rw [objectBindingPattern, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
      eval_delimited_missing_left]
    · rfl
    · rcases skip with h | h <;> simp [tok, eval, hs, h]
  have miss : run grammar src (d+2) .binding_name ctx pos = .fail .miss := by
    change eval src (run grammar src (d+1)) ctx pos bindingName = _
    have hn : NameRole.ordinary.accepts t.kind = false := by
      rcases skip with h | h <;> rw [h] <;> decide +kernel
    simp [bindingName, eval, run_binding_identifier, hs, ha, ho, nameReply, hn]
  rw [functionParameterName_result hs, miss]
  rcases skip with h | h <;> simp [h]

theorem functionParameterStart_result {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos functionParameterStart =
      if t.kind = .rightParen ∨ t.kind = .ellipsis then .hit t pos {}
      else bindReply (optReply pos (call .modifier_list (ctx.enter .typeProbe) pos)) fun _ q =>
        bindReply (eval src call ctx q functionParameterName) fun _ p =>
          eval src call ctx p functionParameterSuffix := by
  have finish (x : Reply Token) : bindReply x (fun y p => .hit y p {}) = x := by
    cases x <;> simp [bindReply, Derivation.append]
  unfold functionParameterStart
  dsimp only
  rw [eval_choice, peek_guard _ hs]
  simp only [Bool.or_eq_true, beq_iff_eq]
  split
  · rfl
  · simp only [choiceReply, eval_map, eval_seq, eval_opt, eval_within, eval_ref, bindReply_assoc,
      bindReply_pure, finish]

theorem functionTypeAhead_hit :
    eval src call ctx pos functionTypeAhead = .hit () stop tr ↔
      stop = pos ∧ tr = {} ∧ ∃ left t q inner,
        scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
        eval src call ctx left.span.stop functionParameterStart = .hit t q inner := by
  constructor
  · intro hit
    rw [functionTypeAhead, eval] at hit
    split at hit
    · contradiction
    next pair _ _ hp =>
      cases hit
      obtain ⟨left, t⟩ := pair
      obtain ⟨_, _, inner, hl, ht, _⟩ := eval_seq_hit.mp hp
      obtain ⟨hs, hk, rfl, _⟩ := normalToken_hit hl
      exact ⟨rfl, rfl, left, t, _, inner, hs, hk, ht⟩
  · rintro ⟨rfl, rfl, left, t, q, inner, hs, hk, ht⟩
    simp [functionTypeAhead, eval, tok, hs, hk, ht]

theorem genericFunctionType_miss :
    eval src call ctx pos genericFunctionType = .fail .miss ↔
      call .type_parameters ctx pos = .fail .miss := by
  rw [genericFunctionType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval_seq]
  simp only [eval_ref, eval_cut]
  cases h : call .type_parameters ctx pos with
  | fail why => cases why <;> simp [bindReply, markReply]
  | hit types q =>
    cases hc : eval src call ctx q (callableTail (r := .function_type) true) with
    | fail why => cases why <;> simp [hc, bindReply, cutReply, markReply]
    | hit => simp [hc, bindReply, cutReply, markReply]

theorem functionType_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos functionType = .hit value stop tr) :
    ∃ types : Option Delimited, ∃ params result p q front first last,
      (match types with
      | some ts => call .type_parameters ctx pos = .hit ts p front
      | none => call .type_parameters ctx pos = .fail .miss ∧ p = pos ∧ front = {} ∧
          eval src call ctx pos functionTypeAhead = .hit () pos {}) ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) p = .hit params q first ∧
      eval src call ctx q (returnAfter (r := .function_type) .arrow) = .hit result stop last ∧
      value = Node.functionType ctx types params result ∧ value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ first.tokens ++ last.tokens,
        ⟨.function_type, if types.isSome then "generic" else "parenthesized", pos, stop⟩ ::
          (front.marks ++ first.marks ++ last.marks)⟩ := by
  rw [functionType, eval] at hit
  split at hit
  next miss =>
    obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨⟨⟩, params, result⟩, hs, rfl⟩ := eval_mapWithContext_hit.mp hm
    obtain ⟨_, _, _, ha, hc, rfl⟩ := eval_seq_hit.mp hs
    obtain ⟨rfl, rfl, _⟩ := functionTypeAhead_hit.mp ha
    obtain ⟨_, q, _, first, last, _, _, hp, _, _, _, hr, rfl⟩ :=
      callableTail_hit strict (eval_cut_hit.mp hc)
    exact ⟨none, params, result, _, q, {}, first, last,
      ⟨genericFunctionType_miss.mp miss, rfl, rfl, ha⟩, hp, hr, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨ts, params, result⟩, hs, rfl⟩ := eval_mapWithContext_hit.mp hm
    obtain ⟨p, front, _, ht, hc, rfl⟩ := eval_seq_hit.mp hs
    obtain ⟨_, q, _, first, last, _, _, hp, _, _, _, hr, rfl⟩ :=
      callableTail_hit strict (eval_cut_hit.mp hc)
    exact ⟨some ts, params, result, p, q, front, first, last, ht, hp, hr, rfl, rfl,
      by simp [Derivation.append]⟩

end Spec.TypeScript.Full
