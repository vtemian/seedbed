import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {r : Rule} {delimiter : TokenKind} {value : Node} {tr : Derivation}

theorem signatureReturn_result :
    eval src call ctx pos signatureReturn =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind = .arrow ∨ t.kind = .colon then
          match call .type_or_predicate (ctx.enter .signatureReturn) t.span.stop with
          | .fail .miss => .fail (.syntaxError t.span.stop)
          | .fail reason => .fail reason
          | .hit n last inner =>
            .hit n last ⟨t :: inner.tokens,
              ⟨.signature_return, if t.kind = .arrow then "arrow" else "colon", pos, last⟩ :: inner.marks⟩
        else .fail .miss := by
  rw [signatureReturn, eval_choice, returnPart, returnPart, eval_tag, ite_eq_left (by rfl),
    eval_tag, ite_eq_left (by rfl)]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, markReply, choiceReply]
  | ok t =>
    by_cases hk : t.kind = .arrow ∨ t.kind = .colon
    · cases hc : call .type_or_predicate (ctx.enter .signatureReturn) t.span.stop with
      | fail reason =>
        rcases hk with h | h <;> cases reason <;> simp [eval, tok, hs, h, hc, markReply, choiceReply]
      | hit =>
        rcases hk with h | h <;> simp [eval, tok, hs, h, hc, markReply, choiceReply, Derivation.append]
    · simp [eval, tok, hs, (not_or.mp hk).1, (not_or.mp hk).2, markReply, choiceReply]

theorem returnAfter_result :
    eval src call ctx pos (returnAfter (r := r) delimiter) =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok t => if t.kind = delimiter then call .signature_return ctx pos else .fail .miss := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [returnAfter, nextKind, eval, hs]
  | ok t =>
    by_cases hk : t.kind = delimiter <;> cases hc : call .signature_return ctx pos <;>
      simp [returnAfter, nextKind, eval, hs, hk, hc, Derivation.append]

theorem returnAfter_hit :
    eval src call ctx pos (returnAfter (r := r) delimiter) = .hit value stop tr ↔
      (∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind = delimiter) ∧
      call .signature_return ctx pos = .hit value stop tr := by
  rw [returnAfter_result]
  cases scan src pos .normal ctx.mode with
  | error => simp
  | ok t => by_cases hk : t.kind = delimiter <;> simp [hk]

theorem returnAfter_run_hit {d : Nat}
    (hit : eval src (run grammar src (d + 1)) ctx pos (returnAfter (r := r) delimiter) =
      .hit value stop tr) :
    (delimiter = .arrow ∨ delimiter = .colon) ∧ ∃ t inner,
      scan src pos .normal ctx.mode = .ok t ∧ t.kind = delimiter ∧
      run grammar src d .type_or_predicate (ctx.enter .signatureReturn) t.span.stop =
        .hit value stop inner ∧
      tr = ⟨t :: inner.tokens,
        ⟨.signature_return, if delimiter = .arrow then "arrow" else "colon", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨⟨t, hs, rfl⟩, hc⟩ := returnAfter_hit.mp hit
  change eval src (run grammar src d) ctx pos signatureReturn = _ at hc
  rw [signatureReturn_result, hs] at hc
  dsimp only at hc
  split at hc
  next allowed =>
    split at hc <;> try contradiction
    next inner parsed => cases hc; exact ⟨allowed, t, inner, hs, rfl, parsed, rfl⟩
  · contradiction

end Spec.TypeScript.Full
