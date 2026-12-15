import Proofs.Parser.CompareAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def comparisonBody : RuleFn := orElse compareFn expression.parse_bitwise_or

theorem parse_comparison_eq : expression.parse_comparison = viaDescend comparisonBody := by
  funext src s pos x
  unfold expression.parse_comparison viaDescend comparisonBody orElse compareFn
  rfl

theorem comparison_body : Spec.pythonGrammar.body .comparison =
    .choice ([cmpAlt] ++ [passAlt .bitwise_or]) := rfl

theorem comparison_not_leftRec : Spec.pythonGrammar.leftRec .comparison = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem comparison_actions (toks : List Spec.Tok) (p : Nat) :
    (∀ q a pairs, Spec.pythonGrammar.action src toks .comparison p q
      (.alt 0 (.seq [.val (.node a), .list pairs])) =
        .node (.compare a (Spec.cmpOps pairs) (Spec.cmpExprs pairs) (Spec.extra toks p q))) ∧
    (∀ q v, Spec.pythonGrammar.action src toks .comparison p q (.alt 1 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun q a pairs => ?_, fun q v => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.comparisonAction]
  · simp [grammar_action, Spec.spineAction, Spec.comparisonAction,
      Spec.passOn]

theorem comparison_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hB : RuleSpec toks src .bitwise_or expression.parse_bitwise_or x)
    (hP : PairSpec toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair x) :
    RawSpec toks src .comparison comparisonBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold comparisonBody
  refine raw_of_alt toks src seeds .comparison _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x compareFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val cmpAlt)
      (compare_alt toks src seeds pos x _ (fun q a pairs => (comparison_actions _ pos.val).1 q a pairs)
        (SeedsFit.lower hfit (by decide)) (SeedsFit.lower hfit (by decide)) he hr hp
        (by scalar_tac) hB hP)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds .comparison .bitwise_or 1 _
        pos x _ (fun q v => (comparison_actions _ pos.val).2 q v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hB)))
  rw [chain_run _ _ .comparison pos.val [cmpAlt] (passAlt .bitwise_or)
    (comparison_not_leftRec) (comparison_body) n]
  rfl

theorem parse_comparison_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec toks src .bitwise_or expression.parse_bitwise_or c)
    (hP : ∀ c, c.val + 1 = b.val →
      PairSpec toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair c) :
    RuleSpec toks src .comparison expression.parse_comparison b := by
  rw [parse_comparison_eq]
  exact desc_rule_step toks src .comparison comparisonBody b
    (fun c hc => comparison_raw_step toks src hr c (hB c hc) (hP c hc))

end seedbed_python.parser
