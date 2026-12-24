import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t next : Token} {value : Node} {tr : Derivation}

theorem jsdocFunctionHead_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos jsdocFunctionHead = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .kwFunction ∧ t.flags = .plain ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } ∧
      ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next ∧ next.kind = .leftParen := by
  obtain ⟨⟨⟨⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hl, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  rw [Doc.eval] at hl
  split at hl
  · contradiction
  next pair _ _ h =>
    cases hl
    obtain ⟨kw, paren⟩ := pair
    obtain ⟨_, _, _, hk, ho, _⟩ := Doc.eval_seq_hit.mp h
    obtain ⟨hs, _, rfl, _⟩ := Read.normalToken_hit hk
    obtain ⟨hts, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict ht
    rw [hs] at hts
    cases hts
    obtain ⟨hn, hnkind, _⟩ := Read.normalToken_hit ho
    exact ⟨hs, kind, plain, rfl, rfl, paren, hn, hnkind⟩

theorem jsdocFunctionSignature_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos jsdocFunctionSignature = .hit value stop tr) :
    ∃ t next params q first result rest, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      t.kind = .kwFunction ∧ t.flags = .plain ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧ next.kind = .leftParen ∧
      call .jsdoc_parameters ctx t.span.stop = .hit params q first ∧
      Doc.eval src.entry src.bytes call ctx q (opt (returnAfter (r := .jsdoc_function_type) .colon)) =
        .hit result stop rest ∧
      value = Node.inContext ctx ⟨t.span.start, stop⟩ .jSDocFunctionType
        (.many params.items (.optional result (.derived .nil))) ∧
      tr = ⟨t :: (first.tokens ++ rest.tokens),
        ⟨.jsdoc_function_type, "signature", pos, stop⟩ :: (first.marks ++ rest.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, params, result, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hh, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, plain, rfl, rfl, paren, hn, hl⟩ := jsdocFunctionHead_hit strict hh
  obtain ⟨q, first, _, ha, ht, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨_, rest, _, hr, he, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_here] at he
  cases he
  exact ⟨t, paren, params, q, first, result, rest, hs, hk, plain, hn, hl, ha, hr, rfl,
    by simp [Derivation.append]⟩

theorem jsdocFunctionType_reference (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwFunction)
    (bare : ∀ u, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok u → u.kind ≠ .leftParen) :
    Doc.eval src.entry src.bytes call ctx pos jsdocFunctionType =
      .hit (Node.reference ctx (Node.inContext ctx t.span .identifier (.derived .nil)) none t.span.stop)
        t.span.stop ⟨[t], [⟨.jsdoc_function_type, "reference", pos, t.span.stop⟩]⟩ := by
  have miss : Doc.eval src.entry src.bytes call ctx pos jsdocFunctionHead = .fail .miss := by
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [jsdocFunctionHead, Doc.eval, tok, hs, hk, hn, Failure.speculate]
    | ok u => simp [jsdocFunctionHead, Doc.eval, tok, hs, hk, hn, bare u hn, Failure.speculate]
  rw [jsdocFunctionType, Doc.eval_choice, jsdocFunctionSignature, jsdocFunctionReference,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_tag, ite_eq_left (by rfl)]
  simp [Form.mapWithContext, Doc.eval, miss, tok, hs, hk, choiceReply, markReply, Derivation.append]

theorem jsdocFunctionType_escape (strict : ctx.flags.typeProbe = false)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .kwFunction)
    (escape : (t.flags.fixed || t.flags.braced) = true)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next) (hl : next.kind = .leftParen) :
    Doc.eval src.entry src.bytes call ctx pos jsdocFunctionType = .fail (.syntaxError t.span.start) := by
  rw [jsdocFunctionType, Doc.eval_choice, jsdocFunctionSignature, Doc.eval_tag, ite_eq_left (by rfl)]
  simp at escape
  simp [Form.mapWithContext, Doc.eval, jsdocFunctionHead, typeKeyword, tok, hs, hk, hn, hl, strict,
    escape, choiceReply, markReply]

end Spec.TypeScript.Full
