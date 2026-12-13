import Proofs.Parser.SliceRange
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def sliceBody : RuleFn := orElse display.slice_range expression.parse_named_expression

theorem parse_slice_eq : display.parse_slice = viaDescend sliceBody := by
  funext src s pos x
  unfold display.parse_slice viaDescend sliceBody orElse
  rfl

theorem slice_body (st : Spec.Stubs) :
    (Spec.grammar st).body .slice = .choice ([sliceAlt0] ++ [passAlt .named_expression]) := rfl

theorem slice_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .slice = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem slice_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    RawSpec st toks src .slice sliceBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold sliceBody
  refine raw_of_alt st toks src seeds .slice _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x display.slice_range _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val sliceAlt0)
      (slice_range_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hE)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .slice .named_expression 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.sliceAction, Spec.passOn])
        (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hN)))
  rw [chain_run st _ _ .slice pos.val [sliceAlt0] (passAlt .named_expression) (slice_not_leftRec st)
    (slice_body st) n]
  rfl

theorem parse_slice_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c) :
    RuleSpec st toks src .slice display.parse_slice b := by
  rw [parse_slice_eq]
  exact desc_rule_step st toks src .slice sliceBody b
    (fun c hc => slice_raw_step st toks src hr c (hE c hc) (hN c hc))

end seedbed_python.parser
