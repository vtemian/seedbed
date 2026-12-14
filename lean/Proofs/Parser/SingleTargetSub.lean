import Proofs.Parser.TPrimaryStep
import Proofs.Parser.StarTwsa
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ssat_eq : target.parse_single_subscript_attribute_target =
    viaDescend (orElse (attrBody .Store) (subBody .Store)) := by
  funext src s pos x
  unfold target.parse_single_subscript_attribute_target viaDescend orElse
  simp only [attribute_eq', subscript_eq']
  rfl

theorem ssat_body (st : Spec.Stubs) : (Spec.grammar st).body .single_subscript_attribute_target =
    .choice ([attrAlt] ++ [subAlt]) := rfl

theorem ssat_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .single_subscript_attribute_target = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem ssat_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .t_primary target.parse_t_primary x)
    (hL : LookaheadSpec st toks src x)
    (hS : RuleSpec st toks src .slices expression.parse_slices x) :
    RawSpec st toks src .single_subscript_attribute_target
      (orElse (attrBody .Store) (subBody .Store)) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have hlater : ∀ M q, pos.val < q → SeedsFit M seeds q := fun M q hq => SeedsFit.later hfit hq
  have c1 := last_spec st toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .single_subscript_attribute_target pos.val)
    (ref_then_spec st toks src seeds .t_primary target.parse_t_primary pos x _ (subTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (sub_tail2_spec st toks src seeds pos x _ he hr hf hS hL .Store
        .single_subscript_attribute_target
        (fun tk p q k j a b => by
          simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.singleSubscriptAttributeTargetAction, Spec.attributeSubscriptAction])))
  have c0 := orElse_spec st toks src seeds pos x (attrBody .Store) _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .single_subscript_attribute_target pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val attrAlt)
    (ref_then_spec st toks src seeds .t_primary target.parse_t_primary pos x _ (attrTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (attr_tail2_spec st toks src seeds pos x _ he hr hf hL .Store
        .single_subscript_attribute_target
        (fun tk p q k i a => by
          simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.singleSubscriptAttributeTargetAction, Spec.attributeSubscriptAction]))) c1
  refine raw_of_alt st toks src seeds .single_subscript_attribute_target _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .single_subscript_attribute_target pos.val [attrAlt] subAlt
    (ssat_not_leftRec st) (ssat_body st) n]
  rfl

theorem parse_single_subscript_attribute_target_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .t_primary target.parse_t_primary c)
    (hL : ∀ c, c.val + 1 = b.val → LookaheadSpec st toks src c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .slices expression.parse_slices c) :
    RuleSpec st toks src .single_subscript_attribute_target
      target.parse_single_subscript_attribute_target b := by
  rw [ssat_eq]
  exact desc_rule_step st toks src .single_subscript_attribute_target _ b
    (fun c hc => ssat_raw_step st toks src hr c (hP c hc) (hL c hc) (hS c hc))

end seedbed_python.parser
