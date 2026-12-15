import Proofs.Parser.PatternClosed
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def patternBody : RuleFn := orElse pattern.parse_as_pattern pattern.parse_or_pattern

theorem parse_pattern_eq : pattern.parse_pattern = viaDescend patternBody := by
  funext src s pos x
  unfold pattern.parse_pattern viaDescend patternBody orElse
  rfl

theorem pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .pattern =
    .choice ([passAlt .as_pattern] ++ [passAlt .or_pattern]) := rfl

theorem pattern_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem pattern_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .pattern p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.patternAction, Spec.passOn]

theorem pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hA : RuleSpec st toks src .as_pattern pattern.parse_as_pattern x)
    (hO : RuleSpec st toks src .or_pattern pattern.parse_or_pattern x) :
    RawSpec st toks src .pattern patternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold patternBody
  refine raw_of_alt st toks src seeds .pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x pattern.parse_as_pattern _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .as_pattern))
      (pass_alt st toks src seeds .pattern .as_pattern 0 _ pos x _
        (fun q v => pattern_actions st _ pos.val q 0 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hA)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .pattern .or_pattern 1 _ pos x _
        (fun q v => pattern_actions st _ pos.val q 1 v)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hO)))
  rw [chain_run st _ _ .pattern pos.val [passAlt .as_pattern] (passAlt .or_pattern)
    (pattern_not_leftRec st) (pattern_body st) n]
  rfl

theorem parse_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hA : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .as_pattern pattern.parse_as_pattern c)
    (hO : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .or_pattern pattern.parse_or_pattern c) :
    RuleSpec st toks src .pattern pattern.parse_pattern b := by
  rw [parse_pattern_eq]
  exact desc_rule_step st toks src .pattern patternBody b
    (fun c hc => pattern_raw_step st toks src c (hA c hc) (hO c hc))

end seedbed_python.parser
