import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation} {value bound yes no : Node}

theorem conditionalTail_blocked (blocked : ctx.flags.allowConditionalType = false ∨
    ∃ next, scan src pos .normal ctx.mode = .ok next ∧ next.precedingLineBreak = true) :
    eval src call ctx pos conditionalTail = .fail .miss := by
  rw [conditionalTail, eval_tag, ite_eq_left (by rfl)]
  rcases blocked with hb | ⟨next, hs, hb⟩
  · simp [eval, conditionalExtends, hb, markReply]
  · cases ha : ctx.flags.allowConditionalType <;>
      simp [eval, conditionalExtends, ha, hs, hb, markReply]

theorem conditionalType_blocked
    (head : call .union_type ctx pos = .hit value stop tr)
    (blocked : ctx.flags.allowConditionalType = false ∨
      ∃ next, scan src stop .normal ctx.mode = .ok next ∧ next.precedingLineBreak = true) :
    eval src call ctx pos conditionalType = .hit value stop
      { tr with marks := ⟨.conditional_type, "union", pos, stop⟩ :: tr.marks } := by
  rw [conditionalType, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl), eval_ref, head]
  simp [markReply, eval_opt, conditionalTail_blocked blocked, optReply, Derivation.append]

theorem conditionalExtends_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos conditionalExtends = .hit t stop tr) :
    ctx.flags.allowConditionalType = true ∧ Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      t.precedingLineBreak = false ∧ t.kind = .kwExtends ∧ t.flags = .plain ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  obtain ⟨⟨_, _, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hg, hp, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, _, _, hx, hk, rfl⟩ := Doc.eval_seq_hit.mp hp
  cases ha : ctx.flags.allowConditionalType <;> simp [Doc.eval, ha] at hg
  obtain ⟨rfl, rfl, rfl⟩ := hg
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs] at hx
  | ok next =>
    rw [Doc.peek_guard _ hs] at hx
    split at hx
    next hb =>
      cases hx
      obtain ⟨hn, ht, he, rfl, rfl⟩ := typeKeyword_hit strict hk
      rw [hs] at hn
      cases hn
      exact ⟨rfl, rfl, by simpa using hb, ht, he, rfl, rfl⟩
    · contradiction

theorem conditionalSeparator_hit {src : Read.Input} {kind : TokenKind} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (conditionalSeparator kind) = .hit () stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  have eq : Doc.eval src.entry src.bytes call ctx pos (conditionalSeparator kind) =
      Doc.eval (owner := .conditional_type) src.entry src.bytes call ctx pos (.map (fun _ => ()) (requiredRight kind)) := by
    simp [conditionalSeparator, Doc.eval, strict]
  rw [eq] at hit
  obtain ⟨t, h, _⟩ := Doc.eval_map_hit.mp hit
  exact ⟨t, requiredRight_hit h⟩

theorem conditionalOperand_strict {src : Read.Input} {r : Rule} (strict : ctx.flags.typeProbe = false) (scope : Scope) :
    Doc.eval src.entry src.bytes call ctx pos (conditionalOperand (r := r) scope) = call .type (ctx.enter scope) pos := by
  simp [conditionalOperand, missingTypeAt, Doc.eval, strict]

theorem conditionalTail_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos conditionalTail = .hit (bound, yes, no) stop tr) :
    ctx.flags.allowConditionalType = true ∧ ∃ t q question p colon first second last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.precedingLineBreak = false ∧
      t.kind = .kwExtends ∧ t.flags = .plain ∧
      call .type (ctx.enter .conditionalBound) t.span.stop = .hit bound q first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok question ∧ question.kind = .question ∧
      call .type (ctx.enter .conditionalArm) question.span.stop = .hit yes p second ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok colon ∧ colon.kind = .colon ∧
      call .type (ctx.enter .conditionalArm) colon.span.stop = .hit no stop last ∧
      tr = ⟨t :: (first.tokens ++ question :: (second.tokens ++ colon :: last.tokens)),
        ⟨.conditional_type, "extends", pos, stop⟩ :: (first.marks ++ second.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, _, ⟨⟩, _, ⟨⟩, _⟩, hp, eq⟩ := Doc.eval_map_hit.mp hm
  cases eq
  obtain ⟨_, _, _, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨ha, hs, hb, hk, he, rfl, rfl⟩ := conditionalExtends_hit strict ht
  obtain ⟨q, first, _, h1, h, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨_, _, _, hq, hy, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨p, second, _, h2, hn, rfl⟩ := Doc.eval_seq_hit.mp hy
  obtain ⟨_, _, last, hl, h3, rfl⟩ := Doc.eval_seq_hit.mp hn
  obtain ⟨question, hsq, hkq, rfl, rfl⟩ := conditionalSeparator_hit strict hq
  obtain ⟨colon, hsl, hkl, rfl, rfl⟩ := conditionalSeparator_hit strict hl
  rw [conditionalOperand_strict strict] at h1 h2 h3
  exact ⟨ha, t, q, question, p, colon, first, second, last, hs, hb, hk, he,
    h1, hsq, hkq, h2, hsl, hkl, h3, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
