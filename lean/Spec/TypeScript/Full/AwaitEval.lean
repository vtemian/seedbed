import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t next : Token} {tr : Derivation}

theorem awaitHead_hit :
    eval src call ctx pos awaitHead = .hit t stop tr ↔
      scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwAwait ∧
      (∃ following, scan src t.span.stop .normal ctx.mode = .ok following ∧
        (ctx.flags.awaitContext || sameLineOperand following) = true) ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  constructor
  · intro hit
    simp only [awaitHead, tok, eval] at hit
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [hs] at hit
    | ok u =>
      by_cases hk : u.kind = .kwAwait
      · cases hn : scan src u.span.stop .normal ctx.mode with
        | error => simp [hs, hk, hn] at hit
        | ok v =>
          by_cases hg : (ctx.flags.awaitContext || sameLineOperand v) = true
          · simp [hs, hk, hn, hg, Derivation.append] at hit
            obtain ⟨rfl, rfl, rfl⟩ := hit
            exact ⟨rfl, hk, ⟨v, hn, hg⟩, rfl, rfl⟩
          · simp [hs, hk, hn, hg] at hit
      · simp [hs, hk] at hit
  · rintro ⟨hs, hk, ⟨v, hn, hg⟩, rfl, rfl⟩
    simp [awaitHead, tok, eval, hs, hk, hn, hg, Derivation.append]

theorem awaitHead_miss (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .kwAwait)
    (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hg : (ctx.flags.awaitContext || sameLineOperand next) = false) :
    eval src call ctx pos awaitHead = .fail .miss := by
  simp [awaitHead, tok, eval, hs, hk, hn, hg]

theorem awaitExpression_miss (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .kwAwait)
    (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hg : (ctx.flags.awaitContext || sameLineOperand next) = false) :
    eval src call ctx pos awaitExpression = .fail .miss := by
  rw [awaitExpression, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    awaitHead_miss hs hk hn hg]
  rfl

theorem awaitExpression_hit {d : Nat} {value : Node}
    (hit : run grammar src (d + 1) .await_expression ctx pos = .hit value stop tr) :
    ∃ t next operand rest, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwAwait ∧
      scan src t.span.stop .normal ctx.mode = .ok next ∧
      (ctx.flags.awaitContext || sameLineOperand next) = true ∧
      run grammar src d .unary_expression (ctx.enter (.jsx .unary)) t.span.stop = .hit operand stop rest ∧
      value = Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .awaitExpression (.child operand .nil) ∧
      tr = ⟨t :: rest.tokens, ⟨.await_expression, "operand", pos, stop⟩ :: rest.marks⟩ := by
  change eval src (run grammar src d) ctx pos awaitExpression = _ at hit
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, operand⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp h
  obtain ⟨_, _, rest, hh, hu, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, ⟨next, hn, hg⟩, rfl, rfl⟩ := awaitHead_hit.mp hh
  exact ⟨t, next, operand, rest, hs, hk, hn, hg, eval_cut_hit.mp hu, rfl, rfl⟩

end Spec.TypeScript.Full
