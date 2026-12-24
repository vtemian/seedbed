import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ConstructorTypeEval
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem functionParameterName_result {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos functionParameterName =
      if t.kind = .kwThis then .hit () t.span.stop { tokens := [t] }
      else match call .binding_name ctx pos with
        | .fail why => .fail why
        | .hit n p trace => if completeParameterName ctx n then .hit () p trace else .fail .miss := by
  by_cases hk : t.kind = .kwThis
  · simp [functionParameterName, Doc.eval, tok, hs, hk]
  · cases h : call .binding_name ctx pos with
    | fail => simp [functionParameterName, Doc.eval, tok, hs, hk, h]
    | hit n p trace =>
      cases hc : completeParameterName ctx n <;> simp [functionParameterName, Doc.eval, tok, hs, hk, h, hc]

theorem functionParameterName_miss (d : Nat) {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (skip : t.kind = .at ∨ t.kind = .ellipsis) :
    Doc.eval src.entry src.bytes (Read.run grammar src (d+2)) ctx pos functionParameterName = .fail .miss := by
  have ha : Read.run grammar src (d+1) .array_binding_pattern ctx pos = .fail .miss := by
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos arrayBindingPattern = _
    rw [arrayBindingPattern, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
      Doc.eval_delimited_missing_left]
    · rfl
    · rcases skip with h | h <;> simp [tok, Doc.eval, hs, h]
  have ho : Read.run grammar src (d+1) .object_binding_pattern ctx pos = .fail .miss := by
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos objectBindingPattern = _
    rw [objectBindingPattern, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
      Doc.eval_delimited_missing_left]
    · rfl
    · rcases skip with h | h <;> simp [tok, Doc.eval, hs, h]
  have miss : Read.run grammar src (d+2) .binding_name ctx pos = .fail .miss := by
    change Doc.eval src.entry src.bytes (Read.run grammar src (d+1)) ctx pos bindingName = _
    have hn : NameRole.ordinary.accepts t.kind = false := by
      rcases skip with h | h <;> rw [h] <;> decide +kernel
    simp [bindingName, Doc.eval, Read.run_binding_identifier, hs, ha, ho, nameReply, hn]
  rw [functionParameterName_result hs, miss]
  rcases skip with h | h <;> simp [h]

theorem functionParameterStart_result {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos functionParameterStart =
      if t.kind = .rightParen ∨ t.kind = .ellipsis then .hit t pos {}
      else bindReply (optReply pos (call .modifier_list (ctx.enter .typeProbe) pos)) fun _ q =>
        bindReply (Doc.eval src.entry src.bytes call ctx q functionParameterName) fun _ p =>
          Doc.eval src.entry src.bytes call ctx p functionParameterSuffix := by
  have finish (x : Reply Token) : bindReply x (fun y p => .hit y p {}) = x := by
    cases x <;> simp [bindReply, Derivation.append]
  unfold functionParameterStart
  dsimp only
  rw [Doc.eval_choice, Doc.peek_guard _ hs]
  simp only [Bool.or_eq_true, beq_iff_eq]
  split
  · rfl
  · simp only [choiceReply, Doc.eval_map, Doc.eval_seq, Doc.eval_opt, Doc.eval_within, Doc.eval_ref, bindReply_assoc,
      bindReply_pure, finish]

theorem functionTypeAhead_hit :
    Doc.eval src.entry src.bytes call ctx pos functionTypeAhead = .hit () stop tr ↔
      stop = pos ∧ tr = {} ∧ ∃ left t q inner,
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
        Doc.eval src.entry src.bytes call ctx left.span.stop functionParameterStart = .hit t q inner := by
  constructor
  · intro hit
    rw [functionTypeAhead, Doc.eval] at hit
    split at hit
    · contradiction
    next pair _ _ hp =>
      cases hit
      obtain ⟨left, t⟩ := pair
      obtain ⟨_, _, inner, hl, ht, _⟩ := Doc.eval_seq_hit.mp hp
      obtain ⟨hs, hk, rfl, _⟩ := Read.normalToken_hit hl
      exact ⟨rfl, rfl, left, t, _, inner, hs, hk, ht⟩
  · rintro ⟨rfl, rfl, left, t, q, inner, hs, hk, ht⟩
    simp [functionTypeAhead, Doc.eval, tok, hs, hk, ht]

theorem genericFunctionType_miss :
    Doc.eval src.entry src.bytes call ctx pos genericFunctionType = .fail .miss ↔
      call .type_parameters ctx pos = .fail .miss := by
  rw [genericFunctionType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval_seq]
  simp only [Doc.eval_ref, Doc.eval_cut]
  cases h : call .type_parameters ctx pos with
  | fail why => cases why <;> simp [bindReply, markReply]
  | hit types q =>
    cases hc : Doc.eval src.entry src.bytes call ctx q (callableTail (r := .function_type) true) with
    | fail why => cases why <;> simp [hc, bindReply, cutReply, markReply]
    | hit => simp [hc, bindReply, cutReply, markReply]

theorem functionType_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos functionType = .hit value stop tr) :
    ∃ types : Option Delimited, ∃ params result p q front first last,
      (match types with
      | some ts => call .type_parameters ctx pos = .hit ts p front
      | none => call .type_parameters ctx pos = .fail .miss ∧ p = pos ∧ front = {} ∧
          Doc.eval src.entry src.bytes call ctx pos functionTypeAhead = .hit () pos {}) ∧
      call .parameter_list (ctx.enter (.parameters .ordinary)) p = .hit params q first ∧
      Doc.eval src.entry src.bytes call ctx q (returnAfter (r := .function_type) .arrow) = .hit result stop last ∧
      value = Node.functionType ctx types params result ∧ value.flags = .ofContext ctx ∧
      tr = ⟨front.tokens ++ first.tokens ++ last.tokens,
        ⟨.function_type, if types.isSome then "generic" else "parenthesized", pos, stop⟩ ::
          (front.marks ++ first.marks ++ last.marks)⟩ := by
  rw [functionType, Doc.eval] at hit
  split at hit
  next miss =>
    obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨⟨⟩, params, result⟩, hs, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
    obtain ⟨_, _, _, ha, hc, rfl⟩ := Doc.eval_seq_hit.mp hs
    obtain ⟨rfl, rfl, _⟩ := functionTypeAhead_hit.mp ha
    obtain ⟨_, q, _, first, last, _, _, hp, _, _, _, hr, rfl⟩ :=
      callableTail_hit strict (Doc.eval_cut_hit.mp hc)
    exact ⟨none, params, result, _, q, {}, first, last,
      ⟨genericFunctionType_miss.mp miss, rfl, rfl, ha⟩, hp, hr, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨ts, params, result⟩, hs, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
    obtain ⟨p, front, _, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hs
    obtain ⟨_, q, _, first, last, _, _, hp, _, _, _, hr, rfl⟩ :=
      callableTail_hit strict (Doc.eval_cut_hit.mp hc)
    exact ⟨some ts, params, result, p, q, front, first, last, ht, hp, hr, rfl, rfl,
      by simp [Derivation.append]⟩

end Spec.TypeScript.Full
