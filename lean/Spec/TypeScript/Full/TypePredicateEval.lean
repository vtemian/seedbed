import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node} {t : Token}

theorem assertsAhead_hit {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos (assertsAhead (r := r)) = .hit () stop tr ↔
      stop = pos ∧ tr = {} ∧ ∃ first next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first ∧
        first.kind = .kwAsserts ∧ Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal = .ok next ∧
        next.precedingLineBreak = false ∧ propertyWord next = true := by
  constructor
  · intro hit
    rw [assertsAhead, Doc.eval] at hit
    split at hit
    · contradiction
    next pair _ _ hp =>
      cases hit
      obtain ⟨first, next⟩ := pair
      obtain ⟨_, _, _, hf, hg, _⟩ := Doc.eval_seq_hit.mp hp
      obtain ⟨hs, hk, rfl, _⟩ := Read.normalToken_hit hf
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
      | error => simp [Doc.eval, hn] at hg
      | ok u =>
        rw [Doc.peek_guard _ hn] at hg
        split at hg
        next ok => exact ⟨rfl, rfl, first, u, hs, hk, hn, by simpa using ok⟩
        · contradiction
  · rintro ⟨rfl, rfl, first, next, hs, hk, hn, hb, hw⟩
    simp [assertsAhead, Doc.eval, tok, hs, hk, hn, hb, hw]

theorem predicateTarget_strict {src : Read.Input} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos (predicateTarget (r := r)) = call .type ctx pos := by
  simp [predicateTarget, missingTypeAt, Doc.eval, strict]

theorem assertionType_result {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .kwIs) (plain : t.flags = .plain)
    (parsed : call .type ctx t.span.stop = .hit value stop tr) :
    Doc.eval src.entry src.bytes call ctx pos assertionType =
      .hit value stop ⟨t :: tr.tokens, ⟨.asserts_predicate, "is", pos, stop⟩ :: tr.marks⟩ := by
  rw [assertionType, Doc.eval_tag, ite_eq_left (by rfl)]
  simp [Doc.eval, typeKeyword, tok, hs, hk, plain, TokenFlags.plain, predicateTarget_strict strict,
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

theorem predicatePart_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (predicatePart label parser) = .hit value stop tr) :
    ∃ subject q first keyword target body, Doc.eval src.entry src.bytes call ctx pos parser = .hit subject q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok keyword ∧ keyword.kind = .kwIs ∧
      keyword.precedingLineBreak = false ∧ keyword.flags = .plain ∧
      call .type ctx keyword.span.stop = .hit target stop body ∧
      value = Node.predicate ctx none subject (some target) ∧
      tr = ⟨first.tokens ++ keyword :: body.tokens,
        ⟨.type_predicate, label.val, pos, stop⟩ :: (first.marks ++ body.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨subject, keyword, target⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, body, hi, hc, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨⟨_, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hi
  obtain ⟨_, _, _, hg, hk, rfl⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_cut_hit, predicateTarget_strict strict] at hc
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | error => simp [Doc.eval, hs] at hg
  | ok t =>
    rw [Doc.peek_guard _ hs] at hg
    split at hg
    next ok =>
      cases hg
      obtain ⟨hn, hu, he, rfl, rfl⟩ := typeKeyword_hit strict hk
      rw [hs] at hn
      cases hn
      exact ⟨subject, q, first, keyword, target, body, hh, hs, hu, by simpa using ok, he, hc, rfl, rfl⟩
    · contradiction

theorem typePredicate_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos typePredicate = .hit value stop tr) :
    ∃ tag subject q first keyword target body,
      ((tag = "this" ∧ call .this_type ctx pos = .hit subject q first) ∨
        (tag = "name" ∧ Doc.eval src.entry src.bytes call ctx pos thisPredicate = .fail .miss ∧
          call .identifier_reference ctx pos = .hit subject q first)) ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok keyword ∧ keyword.kind = .kwIs ∧
      keyword.precedingLineBreak = false ∧ keyword.flags = .plain ∧
      call .type ctx keyword.span.stop = .hit target stop body ∧
      value = Node.predicate ctx none subject (some target) ∧
      tr = ⟨first.tokens ++ keyword :: body.tokens,
        ⟨.type_predicate, tag, pos, stop⟩ :: (first.marks ++ body.marks)⟩ := by
  rw [typePredicate, Doc.eval] at hit
  split at hit
  next miss =>
    obtain ⟨s, q, first, k, v, body, hh, rest⟩ := predicatePart_hit strict hit
    exact ⟨"name", s, q, first, k, v, body, .inr ⟨rfl, miss, hh⟩, rest⟩
  · obtain ⟨s, q, first, k, v, body, hh, rest⟩ := predicatePart_hit strict hit
    exact ⟨"this", s, q, first, k, v, body, .inl ⟨rfl, hh⟩, rest⟩

end Spec.TypeScript.Full
