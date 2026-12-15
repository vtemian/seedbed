import Proofs.Parser.PatternClosed
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def patternBody : RuleFn := orElse pattern.parse_as_pattern pattern.parse_or_pattern

theorem parse_pattern_eq : pattern.parse_pattern = viaDescend patternBody := by
  funext src s pos x
  unfold pattern.parse_pattern viaDescend patternBody orElse
  rfl

theorem pattern_body : Spec.pythonGrammar.body .pattern =
    .choice ([passAlt .as_pattern] ++ [passAlt .or_pattern]) := rfl

theorem pattern_not_leftRec : Spec.pythonGrammar.leftRec .pattern = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem pattern_actions (toks : List Spec.Tok) (p q i : Nat) (v : Spec.Node) :
    Spec.pythonGrammar.action src toks .pattern p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.spineAction,
    Spec.patternAction, Spec.passOn]

theorem pattern_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hA : RuleSpec toks src .as_pattern pattern.parse_as_pattern x)
    (hO : RuleSpec toks src .or_pattern pattern.parse_or_pattern x) :
    RawSpec toks src .pattern patternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold patternBody
  refine raw_of_alt toks src seeds .pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x pattern.parse_as_pattern _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (passAlt .as_pattern))
      (pass_alt toks src seeds .pattern .as_pattern 0 _ pos x _
        (fun q v => pattern_actions _ pos.val q 0 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hA)
      (last_spec toks src seeds pos x _ _ _ 1 _ (pass_alt toks src seeds
        .pattern .or_pattern 1 _ pos x _
        (fun q v => pattern_actions _ pos.val q 1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hO)))
  rw [chain_run _ _ .pattern pos.val [passAlt .as_pattern] (passAlt .or_pattern)
    (pattern_not_leftRec) (pattern_body) n]
  rfl

theorem parse_pattern_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .as_pattern pattern.parse_as_pattern c)
    (hO : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .or_pattern pattern.parse_or_pattern c) :
    RuleSpec toks src .pattern pattern.parse_pattern b := by
  rw [parse_pattern_eq]
  exact desc_rule_step toks src .pattern patternBody b
    (fun c hc => pattern_raw_step toks src c (hA c hc) (hO c hc))

end seedbed_python.parser
