import Proofs.Parser.BareName
import Proofs.Parser.TPrimaryStep
import Proofs.Parser.StarTwsa
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ssatBody : RuleFn := fun src s pos x => do
  let bare ← target.bare_name s pos x
  if bare then noMatchFn src s pos x
  else orElse (attrBody .Store) (subBody .Store) src s pos x

theorem ssat_eq : target.parse_single_subscript_attribute_target = viaDescend ssatBody := by
  funext src s pos x
  unfold target.parse_single_subscript_attribute_target viaDescend ssatBody noMatchFn orElse
  simp only [attribute_eq', subscript_eq']
  rfl

theorem ssat_body : Spec.pythonGrammar.body .single_subscript_attribute_target =
    .choice ([attrAlt] ++ [subAlt]) := rfl

theorem ssat_not_leftRec :
    Spec.pythonGrammar.leftRec .single_subscript_attribute_target = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem ssat_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec toks src .t_primary target.parse_t_primary x)
    (hL : LookaheadSpec toks src x)
    (hS : RuleSpec toks src .slices expression.parse_slices x) :
    RawSpec toks src .single_subscript_attribute_target
      (orElse (attrBody .Store) (subBody .Store)) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have hlater : ∀ M q, pos.val < q → SeedsFit M seeds q := fun M q hq => SeedsFit.later hfit hq
  have c1 := last_spec toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ (specSrc src) (specToks toks) .single_subscript_attribute_target pos.val)
    (ref_then_spec toks src seeds .t_primary target.parse_t_primary pos x _ (subTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (sub_tail2_spec toks src seeds pos x _ he hr hf hS hL .Store
        .single_subscript_attribute_target
        (fun tk p q k j a b => by
          simp [grammar_action, Spec.spineAction,
            Spec.singleSubscriptAttributeTargetAction, Spec.attributeSubscriptAction])))
  have c0 := orElse_spec toks src seeds pos x (attrBody .Store) _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ (specSrc src) (specToks toks) .single_subscript_attribute_target pos.val)
    (cx_mono (specSrc src) (specToks toks) pos.val attrAlt)
    (ref_then_spec toks src seeds .t_primary target.parse_t_primary pos x _ (attrTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (attr_tail2_spec toks src seeds pos x _ he hr hf hL .Store
        .single_subscript_attribute_target
        (fun tk p q k i a => by
          simp [grammar_action, Spec.spineAction,
            Spec.singleSubscriptAttributeTargetAction, Spec.attributeSubscriptAction]))) c1
  refine raw_of_alt toks src seeds .single_subscript_attribute_target _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run _ _ .single_subscript_attribute_target pos.val [attrAlt] subAlt
    (ssat_not_leftRec) (ssat_body) n]
  rfl

private theorem bare_ssat {src : List Nat} {toks : List Spec.Tok} {p : Nat}
    (ht : Spec.run Spec.pythonGrammar src toks 2 [] p .t_primary = some .fail) :
    SpecAns src toks .single_subscript_attribute_target p .noMatch := by
  apply SpecAns.of_fuel (n := 3)
  rw [Spec.parseRule, Spec.run_succ]
  simp [grammar_body, grammar_leftRec, Spec.Rule.leftRecursive,
    Spec.Rule.body, Spec.Body.single_subscript_attribute_target, Spec.Body.rule,
    Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes, Spec.Res.outcome, ht]

theorem parse_single_subscript_attribute_target_step
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec toks src .t_primary target.parse_t_primary c)
    (hL : ∀ c, c.val + 1 = b.val → LookaheadSpec toks src c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .slices expression.parse_slices c) :
    RuleSpec toks src .single_subscript_attribute_target
      target.parse_single_subscript_attribute_target b := by
  rw [ssat_eq]
  refine desc_rule_step toks src .single_subscript_attribute_target ssatBody b ?_
  intro c hc seeds s pos he hfit hg hp hml hm hms
  unfold ssatBody
  step with bare_name_spec s pos c as ⟨bare, hb⟩
  split
  · obtain ⟨_, hn, ht⟩ := hb (by assumption)
    rw [hg.1] at hn ht
    unfold noMatchFn
    step*
    subst_vars
    exact ⟨hg, Grow.refl _, trivial, trivial, hm, bare_ssat (bare_t_primary hn ht), hms⟩
  · exact ssat_raw_step toks src hr c (hP c hc) (hL c hc) (hS c hc)
      seeds s pos he hfit hg hp hml hm hms

end seedbed_python.parser
