import Proofs.Parser.StarTuple
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem parse_star_expressions_eq :
    expression.parse_star_expressions = viaDescend expression.star_expressions_body := by
  funext src s pos x
  unfold expression.parse_star_expressions viaDescend
  rfl

theorem star_expressions_body : Spec.pythonGrammar.body .star_expressions =
    .choice ([starTupleAlt, starSingleAlt] ++ [passAlt .star_expression]) := rfl

theorem star_expressions_not_leftRec :
    Spec.pythonGrammar.leftRec .star_expressions = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem star_expressions_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .star_expression expression.parse_star_expression x) :
    RawSpec toks src .star_expressions expression.star_expressions_body x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .star_expressions _ x pos s (starChain src toks pos.val)
    (fun n => ?_) hg hml hm hms
    (star_expressions_alt toks src seeds pos x _ (SeedsFit.lower hfit (by decide)) he hr hp
      (by scalar_tac) hS)
  rw [chain_run _ _ .star_expressions pos.val [starTupleAlt, starSingleAlt] (passAlt .star_expression)
    (star_expressions_not_leftRec) (star_expressions_body) n]
  rfl

theorem parse_star_expressions_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_expression expression.parse_star_expression c) :
    RuleSpec toks src .star_expressions expression.parse_star_expressions b := by
  rw [parse_star_expressions_eq]
  exact desc_rule_step toks src .star_expressions expression.star_expressions_body b
    (fun c hc => star_expressions_raw_step toks src hr c (hS c hc))

end seedbed_python.parser
