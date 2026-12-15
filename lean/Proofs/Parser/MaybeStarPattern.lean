import Proofs.Parser.PatternAlt
import Proofs.Parser.StarPattern
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def maybeStarPatternBody : RuleFn := orElse pattern.parse_star_pattern pattern.parse_pattern

theorem parse_maybe_star_pattern_eq :
    pattern.parse_maybe_star_pattern = viaDescend maybeStarPatternBody := by
  funext src s pos x
  unfold pattern.parse_maybe_star_pattern viaDescend maybeStarPatternBody orElse
  rfl

theorem maybe_star_pattern_body : Spec.pythonGrammar.body .maybe_star_pattern =
    .choice ([passAlt .star_pattern] ++ [passAlt .pattern]) := rfl

theorem maybe_star_pattern_not_leftRec :
    Spec.pythonGrammar.leftRec .maybe_star_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem maybe_star_pattern_actions (toks : List Spec.Tok) (p q i : Nat)
    (v : Spec.Node) :
    Spec.pythonGrammar.action src toks .maybe_star_pattern p q (.alt i (.seq [.val (.node v)])) =
      .node v := by
  simp [grammar_action, Spec.spineAction,
    Spec.patternAction, Spec.passOn]

theorem maybe_star_pattern_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hS : RuleSpec toks src .star_pattern pattern.parse_star_pattern x)
    (hP : RuleSpec toks src .pattern pattern.parse_pattern x) :
    RawSpec toks src .maybe_star_pattern maybeStarPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold maybeStarPatternBody
  refine raw_of_alt toks src seeds .maybe_star_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x pattern.parse_star_pattern _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (passAlt .star_pattern))
      (pass_alt toks src seeds .maybe_star_pattern .star_pattern 0 _ pos x _
        (fun q v => maybe_star_pattern_actions _ pos.val q 0 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hS)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds
        .maybe_star_pattern .pattern 1 _ pos x _
        (fun q v => maybe_star_pattern_actions _ pos.val q 1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hP)))
  rw [chain_run _ _ .maybe_star_pattern pos.val [passAlt .star_pattern] (passAlt .pattern)
    (maybe_star_pattern_not_leftRec) (maybe_star_pattern_body) n]
  rfl

theorem parse_maybe_star_pattern_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .star_pattern pattern.parse_star_pattern c)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec toks src .pattern pattern.parse_pattern c) :
    RuleSpec toks src .maybe_star_pattern pattern.parse_maybe_star_pattern b := by
  rw [parse_maybe_star_pattern_eq]
  exact desc_rule_step toks src .maybe_star_pattern maybeStarPatternBody b
    (fun c hc => maybe_star_pattern_raw_step toks src c (hS c hc) (hP c hc))

end seedbed_python.parser
