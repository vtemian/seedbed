import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {tr : Derivation} {value : Node} {next : Token}

theorem jumpValue_stops {operand : Body r Node}
    (hs : scan src pos .normal ctx.mode = .ok next)
    (ends : (termination .statement 0 next).isNone = false) :
    eval src call ctx pos (jumpValue operand) = .hit none pos {} := by
  apply eval_opt_none.mpr
  exact ⟨by simp [eval, hs, ends], rfl, rfl⟩

theorem jumpValue_line {operand : Body r Node}
    (hs : scan src pos .normal ctx.mode = .ok next)
    (line : next.precedingLineBreak = true) :
    eval src call ctx pos (jumpValue operand) = .hit none pos {} := by
  apply jumpValue_stops hs
  have someTerm := (termination_statement_iff (pos := 0) (next := next)).mpr
    (.inr (.inr (.inr line)))
  cases h : termination .statement 0 next <;> simp [h] at someTerm ⊢

theorem statementBody_committed :
    eval (owner := r) src call ctx pos statementBody ≠ .fail .miss := by
  rw [statementBody, eval_choice, eval_ref]
  cases call .statement ctx pos with
  | hit => simp [choiceReply]
  | fail reason =>
    cases reason <;> try exact fun h => nomatch h
    change eval (owner := r) src call ctx pos missingExpression ≠ .fail .miss
    cases hs : scan src pos .normal ctx.mode <;>
      simp [missingExpression, eval, Form.mapWithContext, hs]

theorem elseBranch_committed (hs : scan src pos .normal ctx.mode = .ok next)
    (hk : next.kind = .kwElse) :
    eval src call ctx pos elseBranch ≠ .fail .miss := by
  have body := statementBody_committed (src := src) (call := call) (ctx := ctx)
    (r := .if_statement) (pos := next.span.stop)
  rw [elseBranch, eval_tag, ite_eq_left (by rfl), eval_map, eval_seq]
  by_cases bad : (!ctx.flags.typeProbe && (next.flags.fixed || next.flags.braced)) = true
  · simp [typeKeyword, tok, eval, hs, hk, bad, markReply, bindReply]
  have word : eval (owner := .if_statement) src call ctx pos (typeKeyword .kwElse) =
      .hit next next.span.stop { tokens := [next] } := by
    simp [typeKeyword, tok, eval, hs, hk, bad]
  rw [word]
  dsimp only [bindReply]
  cases hb : eval (owner := .if_statement) src call ctx next.span.stop statementBody with
  | fail reason => cases reason <;> first | exact False.elim (body hb) | simp [markReply, bindReply]
  | hit => simp [markReply, bindReply]

theorem ifStatement_nearest (hit : eval src call ctx pos ifStatement = .hit value stop tr) :
    ∃ kw test yes q first rest,
      eval src call ctx pos ifHead = .hit (kw, test, yes) q first ∧
      tr = first.append rest ∧
      ((stop = q ∧ rest = {} ∧ value = Node.inContext ctx ⟨kw.span.start, yes.span.stop⟩
          .ifStatement (.child test (.child yes (.optional none .nil))) ∧
          ∀ t, scan src q .normal ctx.mode = .ok t → t.kind ≠ .kwElse) ∨
        ∃ no, eval src call ctx q elseBranch = .hit no stop rest ∧
          value = Node.inContext ctx ⟨kw.span.start, no.span.stop⟩
            .ifStatement (.child test (.child yes (.optional (some no) .nil)))) := by
  obtain ⟨⟨⟨kw, test, yes⟩, no⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, first, rest, hh, he, rfl⟩ := eval_seq_hit.mp hp
  refine ⟨kw, test, yes, q, first, rest, hh, rfl, ?_⟩
  cases no with
  | some n => exact .inr ⟨n, eval_opt_some.mp he, rfl⟩
  | none =>
    obtain ⟨miss, rfl, rfl⟩ := eval_opt_none.mp he
    exact .inl ⟨rfl, rfl, rfl, fun _ hs hk => elseBranch_committed hs hk miss⟩

end Spec.TypeScript.Full
