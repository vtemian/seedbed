import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {t : Token}

theorem assertsAhead_hit :
    eval src call ctx pos (assertsAhead (r := r)) = .hit () stop tr ↔
      stop = pos ∧ tr = {} ∧ ∃ first next, scan src pos .normal ctx.mode = .ok first ∧
        first.kind = .kwAsserts ∧ scan src first.span.stop .normal ctx.mode = .ok next ∧
        next.precedingLineBreak = false ∧ propertyWord next = true := by
  constructor
  · intro hit
    rw [assertsAhead, eval] at hit
    split at hit
    · contradiction
    next pair _ _ hp =>
      cases hit
      obtain ⟨first, next⟩ := pair
      obtain ⟨_, _, _, hf, hg, _⟩ := eval_seq_hit.mp hp
      obtain ⟨hs, hk, rfl, _⟩ := normalToken_hit hf
      cases hn : scan src first.span.stop .normal ctx.mode with
      | error => simp [eval, hn] at hg
      | ok u =>
        rw [peek_guard _ hn] at hg
        split at hg
        next ok => exact ⟨rfl, rfl, first, u, hs, hk, hn, by simpa using ok⟩
        · contradiction
  · rintro ⟨rfl, rfl, first, next, hs, hk, hn, hb, hw⟩
    simp [assertsAhead, eval, tok, hs, hk, hn, hb, hw]

theorem predicateTarget_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos (predicateTarget (r := r)) = call .type ctx pos := by
  simp [predicateTarget, missingTypeAt, eval, strict]

theorem assertionType_result (strict : ctx.flags.typeProbe = false)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .kwIs) (plain : t.flags = .plain)
    (parsed : call .type ctx t.span.stop = .hit value stop tr) :
    eval src call ctx pos assertionType =
      .hit value stop ⟨t :: tr.tokens, ⟨.asserts_predicate, "is", pos, stop⟩ :: tr.marks⟩ := by
  rw [assertionType, eval_tag, ite_eq_left (by rfl)]
  simp [eval, typeKeyword, tok, hs, hk, plain, TokenFlags.plain, predicateTarget_strict strict,
    parsed, markReply, Derivation.append]

variable {label : Alternative .type_predicate} {parser : Body .type_predicate Node}

theorem predicatePart_miss (head : eval src call ctx pos parser = .hit value stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t)
    (skip : t.precedingLineBreak = true ∨ t.kind ≠ .kwIs) :
    eval src call ctx pos (predicatePart label parser) = .fail .miss := by
  rw [predicatePart, eval_tag]
  split
  case isFalse => rfl
  rw [eval_mapWithContext, eval, head]
  rcases skip with hb | hk
  · simp [eval, predicateIs, hs, hb, markReply]
  · cases hb : t.precedingLineBreak <;>
      simp [eval, predicateIs, hs, hb, typeKeyword, tok, hk, markReply]

theorem thisPredicate_miss (head : call .this_type ctx pos = .hit value stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t)
    (skip : t.precedingLineBreak = true ∨ t.kind ≠ .kwIs) :
    eval src call ctx pos thisPredicate = .fail .miss :=
  predicatePart_miss (parser := .ref .this_type) head hs skip

theorem namedPredicate_miss (head : call .identifier_reference ctx pos = .hit value stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t)
    (skip : t.precedingLineBreak = true ∨ t.kind ≠ .kwIs) :
    eval src call ctx pos namedPredicate = .fail .miss :=
  predicatePart_miss (parser := .ref .identifier_reference) head hs skip

theorem predicatePart_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (predicatePart label parser) = .hit value stop tr) :
    ∃ subject q first keyword target body, eval src call ctx pos parser = .hit subject q first ∧
      scan src q .normal ctx.mode = .ok keyword ∧ keyword.kind = .kwIs ∧
      keyword.precedingLineBreak = false ∧ keyword.flags = .plain ∧
      call .type ctx keyword.span.stop = .hit target stop body ∧
      value = Node.predicate ctx none subject (some target) ∧
      tr = ⟨first.tokens ++ keyword :: body.tokens,
        ⟨.type_predicate, label.val, pos, stop⟩ :: (first.marks ++ body.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨subject, keyword, target⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hh, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, _, body, hi, hc, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨⟨_, _⟩, h, rfl⟩ := eval_map_hit.mp hi
  obtain ⟨_, _, _, hg, hk, rfl⟩ := eval_seq_hit.mp h
  rw [eval_cut_hit, predicateTarget_strict strict] at hc
  cases hs : scan src q .normal ctx.mode with
  | error => simp [eval, hs] at hg
  | ok t =>
    rw [peek_guard _ hs] at hg
    split at hg
    next ok =>
      cases hg
      obtain ⟨hn, hu, he, rfl, rfl⟩ := typeKeyword_hit strict hk
      rw [hs] at hn
      cases hn
      exact ⟨subject, q, first, keyword, target, body, hh, hs, hu, by simpa using ok, he, hc, rfl, rfl⟩
    · contradiction

theorem typePredicate_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos typePredicate = .hit value stop tr) :
    ∃ tag subject q first keyword target body,
      ((tag = "this" ∧ call .this_type ctx pos = .hit subject q first) ∨
        (tag = "name" ∧ eval src call ctx pos thisPredicate = .fail .miss ∧
          call .identifier_reference ctx pos = .hit subject q first)) ∧
      scan src q .normal ctx.mode = .ok keyword ∧ keyword.kind = .kwIs ∧
      keyword.precedingLineBreak = false ∧ keyword.flags = .plain ∧
      call .type ctx keyword.span.stop = .hit target stop body ∧
      value = Node.predicate ctx none subject (some target) ∧
      tr = ⟨first.tokens ++ keyword :: body.tokens,
        ⟨.type_predicate, tag, pos, stop⟩ :: (first.marks ++ body.marks)⟩ := by
  rw [typePredicate, eval] at hit
  split at hit
  next miss =>
    obtain ⟨s, q, first, k, v, body, hh, rest⟩ := predicatePart_hit strict hit
    exact ⟨"name", s, q, first, k, v, body, .inr ⟨rfl, miss, hh⟩, rest⟩
  · obtain ⟨s, q, first, k, v, body, hh, rest⟩ := predicatePart_hit strict hit
    exact ⟨"this", s, q, first, k, v, body, .inl ⟨rfl, hh⟩, rest⟩

end Spec.TypeScript.Full
