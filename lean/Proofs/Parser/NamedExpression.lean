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

theorem named_body (st : Spec.Stubs) : (Spec.grammar st).body .named_expression =
    .choice ([passAlt .assignment_expression] ++
      [.seq [.ref .expression, .notAhead (.tok .ColonEqual)]]) := rfl

theorem named_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .named_expression = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem named_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q v, (Spec.grammar st).action src toks .named_expression p q
      (.alt 0 (.seq [.val (.node v)])) = .node v) ∧
    (∀ p q v, (Spec.grammar st).action src toks .named_expression p q
      (.alt 1 (.seq [.val (.node v), .empty])) = .node v) := by
  refine ⟨fun p q v => ?_, fun p q v => ?_⟩ <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.namedExpressionAction, Spec.passOn]

theorem named_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression x)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .named_expression namedBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold namedBody
  refine raw_of_alt st toks src seeds .named_expression _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .assignment_expression))
      (pass_alt st toks src seeds .named_expression .assignment_expression 0 _ pos x _
        (fun q v => (named_actions st _).1 _ q v) (SeedsFit.lower hfit (by simp [rank])) he hp
        (by scalar_tac) hA)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (not_followed_alt st toks src seeds .named_expression .expression 1 _ .ColonEqual kind_colon pos x
          (fun q v => (named_actions st _).2 _ q v) _ (SeedsFit.lower hfit (by simp [rank])) he hp
          (by scalar_tac) hE)))
  rw [chain_run st _ _ .named_expression pos.val [passAlt .assignment_expression]
    (.seq [.ref .expression, .notAhead (.tok .ColonEqual)])
    (named_not_leftRec st) (named_body st) n]
  rfl

theorem parse_named_expression_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .assignment_expression expression.parse_assignment_expression c)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .named_expression expression.parse_named_expression b := by
  rw [parse_named_expression_eq]
  exact desc_rule_step st toks src .named_expression namedBody b
    (fun c hc => named_raw_step st toks src c (hA c hc) (hE c hc))

end seedbed_python.parser
