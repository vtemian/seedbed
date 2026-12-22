import Spec.TypeScript.Full.PowerEval
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {value : Node} {tr : Derivation}

theorem missingExpression_result {r : Rule} :
    eval src call ctx pos (missingExpression (r := r)) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => .fail (.syntaxError (if t.kind == .eof then pos else t.span.start)) := by
  cases h : scan src pos .normal ctx.mode <;>
    simp [missingExpression, eval_mapWithContext, eval, h, Node.inContext, Node.span]

theorem typeAssertion_tsx (mode : ctx.mode = .tsx) :
    eval src call ctx pos typeAssertion = .fail .miss := by
  rw [typeAssertion, eval_tag]
  simp [enabled, Rule.alts, group, mode]

theorem typeAssertion_hit
    (hit : run grammar src (d + 1) .type_assertion ctx pos = .hit value stop tr) :
    ctx.mode = .ts ∧ ∃ left ty q first right operand last,
      scan src pos .normal ctx.mode = .ok left ∧ left.kind = .less ∧
      run grammar src d .type ctx left.span.stop = .hit ty q first ∧
      scan src q .typeDelimiter ctx.mode = .ok right ∧ right.kind = .greater ∧
      run grammar src d .unary_expression ctx right.span.stop = .hit operand stop last ∧
      value = Node.inContext ctx ⟨left.span.start, operand.span.stop⟩ .typeAssertionExpression
        (.child ty (.child operand .nil)) ∧
      tr = ⟨left :: (first.tokens ++ right :: last.tokens),
        ⟨.type_assertion, "angle", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  change eval src (run grammar src d) ctx pos typeAssertion = _ at hit
  obtain ⟨hen, _, h, rfl⟩ := eval_tag_hit.mp hit
  refine ⟨by simpa [enabled, Rule.alts, group] using hen, ?_⟩
  obtain ⟨⟨left, ty, right, operand⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp h
  obtain ⟨_, _, _, hl, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hl
  obtain ⟨q, first, _, hty, hr, rfl⟩ := eval_seq_hit.mp (eval_cut_hit.mp ht)
  obtain ⟨_, _, last, hc, ho, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨hscan, hg, rfl, rfl⟩ := typeArgumentClose_hit hc
  refine ⟨left, ty, q, first, right, operand, last, hs, hk, hty, hscan, hg, ?_, rfl, rfl⟩
  rw [eval] at ho
  split at ho
  · rw [missingExpression_result] at ho
    split at ho <;> contradiction
  · exact ho

theorem typeAssertion_power {next : Token}
    (hit : run grammar src (d + 1) .type_assertion ctx pos = .hit value stop tr)
    (hn : scan src stop .normal ctx.mode = .ok next) (hk : next.kind = .power) :
    run grammar src (d + 3) .exponentiation_expression ctx pos =
      .fail (.syntaxError value.span.start) := by
  obtain ⟨mode, first, _, _, _, _, _, _, hs, hl, _, _, _, _, hv, _⟩ := typeAssertion_hit hit
  have ha : run grammar src (d + 1) .await_expression ctx pos = .fail .miss := by
    change eval src (run grammar src d) ctx pos awaitExpression = _
    rw [awaitExpression, eval_tag, ite_eq_left (by rfl)]
    simp [eval_mapWithContext, eval, awaitHead, tok, hs, hl, markReply]
  have hu : run grammar src (d + 2) .unary_expression ctx pos = .hit value stop
      { tr with marks := ⟨.unary_expression, "assertion", pos, stop⟩ :: tr.marks } := by
    change eval src (run grammar src (d + 1)) ctx pos unaryExpression = _
    simp only [unaryExpression, unaryPrefixes, List.foldr_cons, List.foldr_nil]
    repeat
      erw [eval, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, tok, eval, hs]
      simp only [hl, reduceCtorEq, false_and, ite_false, markReply]
    erw [eval, eval_tag, ite_eq_left (by rfl), eval_ref, ha]
    simp only [markReply]
    erw [eval, eval_tag, eval_ref, hit]
    simp [enabled, Rule.alts, group, mode, markReply]
  have he := exponentiation_error hs (by rw [hl, mode]; rfl) hu hn hk
  rw [hv]
  exact he

end Spec.TypeScript.Full
