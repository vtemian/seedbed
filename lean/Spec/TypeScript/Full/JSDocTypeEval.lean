import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeSeriesEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

private theorem splitToken_hit {r : Rule} {kind : TokenKind} {t : Token}
    (hit : eval (owner := r) src call ctx pos (.tok .typeDelimiter kind) = .hit t stop tr) :
    scan src pos .typeDelimiter ctx.mode = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [eval] at hit
  split at hit <;> grind

theorem jsdocAllType_hit (hit : eval src call ctx pos jsdocAllType = .hit value stop tr) :
    ∃ t, scan src pos .typeDelimiter ctx.mode = .ok t ∧ t.kind = .star ∧ stop = t.span.stop ∧
      value = Node.inContext ctx t.span .jSDocAllType .nil ∧
      tr = ⟨[t], [⟨.jsdoc_all_type, "star", pos, stop⟩]⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨t, ht, rfl⟩ := eval_mapWithContext_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := splitToken_hit ht
  exact ⟨t, hs, hk, rfl, rfl, rfl⟩

theorem jsdocQuestionType_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos jsdocQuestionType = .hit value stop tr) :
    ∃ t next, scan src pos .typeDelimiter ctx.mode = .ok t ∧ t.kind = .question ∧
      scan src t.span.stop .typeDelimiter ctx.mode = .ok next ∧
      if unknownBoundary next.kind then
        stop = t.span.stop ∧ value = Node.inContext ctx t.span .jSDocUnknownType .nil ∧
        tr = ⟨[t], [⟨.jsdoc_question_type, "unknown", pos, stop⟩]⟩
      else ∃ n inner, call .type ctx t.span.stop = .hit n stop inner ∧
        value = Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .jSDocNullableType
          (.child n (.flag false .nil)) ∧
        tr = ⟨t :: inner.tokens, ⟨.jsdoc_question_type, "nullable", pos, stop⟩ :: inner.marks⟩ := by
  simp only [jsdocQuestionType, eval_choice, choiceReply] at hit
  split at hit
  next miss =>
    obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨t, n⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp h
    obtain ⟨_, _, inner, ht, hc, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨hs, hk, rfl, rfl⟩ := splitToken_hit ht
    rw [eval_tag, ite_eq_left (by rfl)] at miss
    cases hn : scan src t.span.stop .typeDelimiter ctx.mode with
    | error => simp [eval, Form.mapWithContext, hs, hk, hn, markReply] at miss
    | ok next =>
      cases hb : unknownBoundary next.kind
      · rw [eval_cut_hit] at hc
        simp [missingTypeAt, eval, strict] at hc
        exact ⟨t, next, hs, hk, hn, by rw [hb]; exact ⟨n, inner, hc, rfl, rfl⟩⟩
      · simp [eval, Form.mapWithContext, hs, hk, hn, hb, markReply] at miss
  · obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨t, next⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp h
    obtain ⟨_, _, _, ht, hg, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨hs, hk, rfl, rfl⟩ := splitToken_hit ht
    cases hn : scan src t.span.stop .typeDelimiter ctx.mode with
    | error => simp [eval, hn] at hg
    | ok u =>
      rw [peek_guard _ hn] at hg
      split at hg
      next hb => cases hg; exact ⟨t, next, hs, hk, hn, by rw [hb]; exact ⟨rfl, rfl, rfl⟩⟩
      · contradiction

theorem jsdocNonNullableType_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos jsdocNonNullableType = .hit value stop tr) :
    ∃ t next n inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .bang ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧
      choiceReply (if bangReferenceName next.kind then call .type_reference ctx t.span.stop
        else .fail .miss) (call .primary_type ctx t.span.stop) = .hit n stop inner ∧
      value = Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .jSDocNonNullableType
        (.child n (.flag false .nil)) ∧
      tr = ⟨t :: inner.tokens, ⟨.jsdoc_non_nullable_type, "bang", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, n⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp h
  obtain ⟨_, _, inner, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  simp only [Doc.eval_cut_hit, bangOperand, Doc.eval_choice, missingConstituent_strict strict] at hc
  cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => simp [choiceReply, Doc.eval, hn] at hc
  | ok next =>
    refine ⟨t, next, n, inner, hs, hk, hn, ?_, rfl, rfl⟩
    cases hb : bangReferenceName next.kind <;> cases hr : call .type_reference ctx t.span.stop <;>
      simpa [Doc.eval, hn, hb, hr, choiceReply, Derivation.append] using hc

end Spec.TypeScript.Full
