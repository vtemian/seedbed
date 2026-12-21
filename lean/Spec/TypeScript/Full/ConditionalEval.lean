import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {value : Node}

private theorem seq_miss {α β : Type} {r : Rule} {a : Body r α} {b : Body r β}
    {call : Call Value} (h : eval src call ctx pos (.seq a b) = .fail .miss) :
    eval src call ctx pos a = .fail .miss ∨ ∃ q, eval src call ctx q b = .fail .miss := by
  rw [eval_seq] at h
  cases ha : eval src call ctx pos a with
  | fail => exact .inl (by simpa [ha, bindReply] using h)
  | hit x q =>
    refine .inr ⟨q, ?_⟩
    cases hb : eval src call ctx q b <;> simp [ha, hb, bindReply] at h ⊢
    exact h

private theorem cut_not_miss {α : Type} {r : Rule} {a : Body r α} {call : Call Value} :
    eval src call ctx pos (.cut a) ≠ .fail .miss := by
  rw [eval_cut]
  cases eval src call ctx pos a with
  | fail reason => cases reason <;> simp [cutReply]
  | hit => simp [cutReply]

theorem conditional_hit (hit :
    run grammar src (d + 1) .conditional_expression ctx pos = .hit value stop tr) :
    (∃ first, run grammar src d .logical_or ctx pos = .hit value stop first ∧
      eval src (run grammar src d) ctx stop (tok (r := .conditional_expression) .question) = .fail .miss) ∨
    ∃ head question yes colon no p q j k t1 t2 t3 t4 t5,
      run grammar src d .logical_or ctx pos = .hit head p t1 ∧
      eval src (run grammar src d) ctx p (tok (r := .conditional_expression) .question) = .hit question q t2 ∧
      run grammar src d .assignment_expression (ctx.enter .conditionalTrue) q = .hit yes j t3 ∧
      eval src (run grammar src d) ctx j (tok (r := .conditional_expression) .colon) = .hit colon k t4 ∧
      run grammar src d .assignment_expression ctx k = .hit no stop t5 ∧
      value = Node.conditional ctx head question.span yes colon.span no := by
  change eval src (run grammar src d) ctx pos conditionalExpression = _ at hit
  obtain ⟨⟨head, tail⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨p, _, _, hh, ht, _⟩ := eval_seq_hit.mp h
  obtain ⟨_, t1, h1, _⟩ := eval_tag_hit.mp hh
  cases tail with
  | none =>
    obtain ⟨miss, rfl, _⟩ := eval_opt_none.mp ht
    refine .inl ⟨t1, h1, ?_⟩
    rw [eval_tag, ite_eq_left (by rfl)] at miss
    simp only [markReply] at miss
    split at miss
    next he =>
      simp only [Reply.fail.injEq] at miss
      subst_vars
      rcases seq_miss he with hq | ⟨_, hy⟩
      · exact hq
      rcases seq_miss hy with hc | ⟨_, hn⟩
      · exact (cut_not_miss hc).elim
      rcases seq_miss hn with hl | ⟨_, hr⟩
      · exact (cut_not_miss hl).elim
      · exact (cut_not_miss hr).elim
    next => contradiction
  | some terms =>
    obtain ⟨question, yes, colon, no⟩ := terms
    obtain ⟨_, _, hs, _⟩ := eval_tag_hit.mp (eval_opt_some.mp ht)
    obtain ⟨q, t2, _, h2, hy, _⟩ := eval_seq_hit.mp hs
    obtain ⟨j, t3, _, h3, hn, _⟩ := eval_seq_hit.mp hy
    obtain ⟨k, t4, t5, h4, h5, _⟩ := eval_seq_hit.mp hn
    exact .inr ⟨head, question, yes, colon, no, p, q, j, k, t1, t2, t3, t4, t5,
      h1, h2, eval_cut_hit.mp h3, eval_cut_hit.mp h4, eval_cut_hit.mp h5, rfl⟩

end Spec.TypeScript.Full
