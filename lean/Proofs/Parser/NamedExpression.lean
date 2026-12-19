import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def namedBody : RuleFn :=
  orElse expression.parse_assignment_expression (notFollowedFn .ColonEqual expression.parse_expression)

theorem parse_named_expression_eq : expression.parse_named_expression = viaDescend namedBody := by
  funext src s pos x
  unfold expression.parse_named_expression viaDescend namedBody orElse notFollowedFn
    expression.expression_without_walrus
  rfl

theorem named_body : Spec.pythonGrammar.body .named_expression =
    .choice ([passAlt .assignment_expression] ++
      [.seq [.ref .expression, .notAhead (.tok .ColonEqual)]]) := rfl

theorem named_not_leftRec : Spec.pythonGrammar.leftRec .named_expression = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem named_actions (toks : List Spec.Tok) :
    (∀ p q v, Spec.pythonGrammar.action src toks .named_expression p q
      (.alt 0 (.seq [.val (.node v)])) = .node v) ∧
    (∀ p q v, Spec.pythonGrammar.action src toks .named_expression p q
      (.alt 1 (.seq [.val (.node v), .empty])) = .node v) := by
  refine ⟨fun p q v => ?_, fun p q v => ?_⟩ <;>
    simp [grammar_action, Spec.spineAction,
      Spec.namedExpressionAction, Spec.passOn]

theorem named_of_plain {src : List Nat} {toks : List Spec.Tok} {p q : Nat} {v : Spec.Node}
    (hp : Spec.kindAt toks (p + 1) ≠ some .ColonEqual)
    (hq : Spec.kindAt toks q ≠ some .ColonEqual)
    (h : SpecAns src toks .expression p (.matched (.node v) q)) :
    SpecAns src toks .named_expression p (.matched (.node v) q) := by
  obtain ⟨i, hi⟩ := ev_run h
  have hexpr := hi (i + 1) (by scalar_tac)
  have ha : Spec.run Spec.pythonGrammar src toks (i + 1) [] p .assignment_expression =
      some .fail := by
    rw [Spec.run_succ]
    by_cases hn : Spec.kindAt toks p = some .Name <;>
      simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
        Spec.Body.assignment_expression, Spec.Body.rule, Spec.exec, Spec.execChoice,
        Spec.execSeq, Spec.ruleRes, Spec.Peg.isCut, hn, hp]
  refine SpecAns.of_fuel (n := i + 2) ?_
  rw [Spec.parseRule, Spec.run_succ]
  simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive, Spec.Rule.body,
    Spec.Body.named_expression, Spec.Body.rule, Spec.exec, Spec.execChoice, Spec.execSeq,
    Spec.seedFor, Spec.ruleRes, Spec.Peg.isCut, Spec.notAheadRes, Spec.Res.outcome,
    hq, ha, hexpr, resOf, (named_actions (src := src) toks).2]

theorem named_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hA : RuleSpec toks src .assignment_expression expression.parse_assignment_expression x)
    (hE : RuleSpec toks src .expression expression.parse_expression x) :
    RawSpec toks src .named_expression namedBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold namedBody
  refine raw_of_alt toks src seeds .named_expression _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (passAlt .assignment_expression))
      (pass_alt toks src seeds .named_expression .assignment_expression 0 _ pos x _
        (fun q v => (named_actions _).1 _ q v) (SeedsFit.lower hfit (by decide)) he hp
        (by scalar_tac) hA)
      (last_spec toks src seeds pos x _ _ _ 1 _
        (not_followed_alt toks src seeds .named_expression .expression 1 _ .ColonEqual kind_colon pos x
          (fun q v => (named_actions _).2 _ q v) _ (SeedsFit.lower hfit (by decide)) he hp
          (by scalar_tac) hE)))
  rw [chain_run _ _ .named_expression pos.val [passAlt .assignment_expression]
    (.seq [.ref .expression, .notAhead (.tok .ColonEqual)])
    (named_not_leftRec) (named_body) n]
  rfl

theorem parse_named_expression_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .assignment_expression expression.parse_assignment_expression c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec toks src .expression expression.parse_expression c) :
    RuleSpec toks src .named_expression expression.parse_named_expression b := by
  rw [parse_named_expression_eq]
  exact desc_rule_step toks src .named_expression namedBody b
    (fun c hc => named_raw_step toks src c (hA c hc) (hE c hc))

end seedbed_python.parser
