import Spec.TypeScript.Full.RelationalRest

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d : Nat} {t : Token} {extra : Rule → Bool}

private def assertionError (d : Nat) (t : Token) : Failure :=
  if t.precedingLineBreak then .miss
  else if t.flags.fixed || t.flags.braced then .syntaxError t.span.start
  else if d = 0 then .exhausted else .pending .type

private theorem issue_known (hk : t.kind = .kwAs ∨ t.kind = .kwSatisfies) :
    (relationalIssue d t).getD .miss = assertionError d t := by
  rw [relationalIssue, ite_eq_left hk, assertionError]
  cases t.precedingLineBreak <;> cases (t.flags.fixed || t.flags.braced) <;> rfl

private theorem eval_assertionTail (a : Assertion) (off : extra .type = false)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx pos a.tail =
      .fail (if t.kind = a.token then assertionError d t else .miss) := by
  have active : enabled .relational a.label ctx = true := by cases a <;> rfl
  rw [Assertion.tail, eval_tag, ite_eq_left active, eval_mapWithContext, eval, eval,
    postfixToken, eval, tok, eval, hs]
  by_cases keyword : t.kind = a.token
  case neg => simp [keyword, markReply]
  have ne : t.kind ≠ .eof := by rw [keyword]; cases a <;> decide
  simp only [ite_eq_left (And.intro keyword ne), ite_eq_left keyword, assertionError]
  cases t.precedingLineBreak with
  | true => rfl
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    cases (t.flags.fixed || t.flags.braced) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_cut, eval_ref, run, incremental_pending rfl off]
      cases d <;> rfl

private theorem choice_end (why : Failure) :
    choiceReply (.fail why) (.fail .miss) = (.fail why : Reply (Node → Node)) := by
  cases why <;> rfl

theorem eval_relationalAssertion (off : extra .type = false)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx pos assertionSuffix =
      .fail ((relationalIssue d t).getD .miss) := by
  rw [assertionSuffix, eval_map, eval_seq, eval_choice,
    eval_assertionTail .asType off hs, eval_assertionTail .satisfies off hs]
  by_cases a : t.kind = .kwAs
  · have other : t.kind ≠ .kwSatisfies := by rw [a]; decide
    simp only [Assertion.token, ite_eq_left a, ite_eq_right other, choice_end,
      issue_known (Or.inl a)]
    rfl
  by_cases b : t.kind = .kwSatisfies
  · simp only [Assertion.token, ite_eq_right a, ite_eq_left b, issue_known (Or.inr b)]
    rfl
  have neither : ¬ (t.kind = .kwAs ∨ t.kind = .kwSatisfies) := fun h => h.elim a b
  simp only [Assertion.token, ite_eq_right a, ite_eq_right b, relationalIssue, ite_eq_right neither]
  rfl

end Spec.TypeScript.Full
