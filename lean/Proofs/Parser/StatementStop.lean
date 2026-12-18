import Proofs.Parser.ExprStart
import Proofs.Parser.Grow

namespace seedbed_python.parser

private theorem stop_of_body {src : List Nat} {toks : List Spec.Tok} {p n : Nat} {r : Spec.Rule}
    (hl : Spec.pythonGrammar.leftRec r = false)
    (hb : Spec.exec src toks (Spec.run Spec.pythonGrammar src toks n []) []
      (Spec.pythonGrammar.body r) p = some .fail) :
    Spec.run Spec.pythonGrammar src toks (n + 1) [] p r = some .fail := by
  rw [Spec.run_succ, hl, Spec.keep_nil, ite_eq_right (by decide), hb]
  rfl

theorem statement_stop (src : List Nat) (toks : List Spec.Tok) (p : Nat) (k : token.TokenKind)
    (hk : Spec.kindAt toks p = some k) (h : k = .Dedent ∨ k = .EndOfFile) :
    Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p .statement) .fail := by
  have hb : ExprStart.Blocked toks p := ⟨k, hk, by rcases h with rfl | rfl <;> rfl⟩
  have hs (w : List Nat) : Spec.softAt src toks p w = false := by
    unfold Spec.kindAt at hk
    unfold Spec.softAt
    cases he : toks[p]? with
    | none => simp [he] at hk
    | some t =>
      simp [he] at hk
      rcases h with rfl | rfl <;> simp [hk]
  have he := ExprStart.run_fail src toks p hb 46 [] (by intro a ha; contradiction)
  have ha := he .assignment rfl (by decide)
  have hx := he .star_expressions rfl (by decide)
  have hm : Spec.run Spec.pythonGrammar src toks 47 [] p .match_stmt = some .fail := by
    apply stop_of_body rfl
    simp [grammar_body, Spec.Rule.body, Spec.Body.match_stmt, Spec.Body.rule, Spec.exec,
      Spec.execSeq, Spec.execChoice, hs]
  have hc : Spec.run Spec.pythonGrammar src toks 48 [] p .compound_stmt = some .fail := by
    apply stop_of_body rfl
    rcases h with rfl | rfl <;>
      simp [grammar_body, Spec.Rule.body, Spec.Body.compound_stmt, Spec.Body.rule, Spec.exec,
        Spec.execSeq, Spec.execChoice, Spec.seedFor, Spec.aheadRes, hk, hm]
  have hi : Spec.run Spec.pythonGrammar src toks 47 [] p .simple_stmt = some .fail := by
    apply stop_of_body rfl
    rcases h with rfl | rfl <;>
      simp [grammar_body, Spec.Rule.body, Spec.Body.simple_stmt, Spec.Body.rule, Spec.exec,
        Spec.execSeq, Spec.execChoice, Spec.seedFor, Spec.aheadRes, hk, hs, ha, hx]
  have hl : Spec.run Spec.pythonGrammar src toks 48 [] p .simple_stmts = some .fail := by
    apply stop_of_body rfl
    simp [grammar_body, Spec.Rule.body, Spec.Body.simple_stmts, Spec.Body.rule, Spec.exec,
      Spec.execSeq, Spec.execChoice, Spec.seedFor, hi]
  refine ⟨49, fun n hn => Spec.run_mono src toks Spec.pythonGrammar hn ?_⟩
  apply stop_of_body rfl
  simp [grammar_body, Spec.Rule.body, Spec.Body.statement, Spec.Body.rule, Spec.exec,
    Spec.execSeq, Spec.execChoice, Spec.seedFor, hc, hl]

end seedbed_python.parser
