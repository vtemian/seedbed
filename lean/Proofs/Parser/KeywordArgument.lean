import Proofs.Parser.ArgGather
import Proofs.Parser.PrimaryExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.KeywordArgument

theorem positional {toks : List Spec.Tok} {p : Nat} (src : List Nat)
    (hn : Spec.kindAt toks p = some .Name) (he : Spec.kindAt toks (p + 1) = some .Equal) :
    Eventually (fun n => cx src toks p n elemA) .fail := by
  obtain ⟨i, hi⟩ := ev_run (PrimaryExpression.keyword_name src hn he)
  refine ⟨i + 1, fun n h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by scalar_tac)
  have hr := hi (m + 1) (by scalar_tac)
  simp only [cx, argX, Spec.exec, Spec.execChoice, Spec.execSeq, hr]
  simp [resOf, Spec.run_succ, grammar_body, grammar_leftRec,
    Spec.Rule.leftRecursive, Spec.Rule.body, Spec.Body.rule, Spec.Body.starred_expression,
    Spec.Body.assignment_expression, Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor,
    Spec.Peg.isCut, Spec.ruleRes, Spec.notAheadRes, hn, he]

theorem generator {src : List Nat} {toks : List Spec.Tok} {p : Nat}
    (ho : Spec.kindAt toks p = some .Lpar)
    (hn : Spec.kindAt toks (p + 1) = some .Name)
    (he : Spec.kindAt toks (p + 2) = some .Equal) :
    SpecAns src toks .genexp p .noMatch := by
  obtain ⟨n, hx⟩ := PrimaryExpression.keyword_name src hn he
  have hexpr := run_of_parseRule (hx (n + 2) (by scalar_tac))
  have ha : Spec.run Spec.pythonGrammar src toks (n + 2) [] (p + 1) .assignment_expression =
      some .fail := by
    rw [Spec.run_succ]
    simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
      Spec.Body.assignment_expression, Spec.Body.rule, Spec.exec, Spec.execChoice,
      Spec.execSeq, Spec.ruleRes, Spec.Peg.isCut, hn, he]
  have hf : Spec.run Spec.pythonGrammar src toks (n + 2) [] (p + 2) .for_if_clauses =
      some .fail := by
    simp [Spec.run_succ, grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
      Spec.Body.for_if_clauses, Spec.Body.for_if_clause, Spec.Body.rule, Spec.exec, Spec.execChoice,
      Spec.execSeq, Spec.seedFor, Spec.ruleRes, Spec.iterate, Spec.plusRes, he]
  refine SpecAns.of_fuel (n := n + 3) ?_
  rw [Spec.parseRule, Spec.run_succ]
  simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
    Spec.Body.genexp, Spec.Body.rule, Spec.exec, Spec.execChoice, Spec.execSeq,
    Spec.seedFor, Spec.ruleRes, Spec.Peg.isCut, Spec.notAheadRes, Spec.Res.outcome,
    ho, he, ha, hf, hexpr, resOf]

end seedbed_python.parser.KeywordArgument
