import Proofs.Parser.ParenGen
import Proofs.Parser.StarTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def singleTargetBody : RuleFn :=
  orElse target.parse_single_subscript_attribute_target
    (tokElse .Name starNameProd (parenGen target.parse_single_target))

theorem single_group_eq : target.single_target_group = parenGen target.parse_single_target := by
  funext src s pos x
  unfold target.single_target_group parenGen
  rfl

theorem parse_single_target_eq : target.parse_single_target = viaDescend singleTargetBody := by
  funext src s pos x
  unfold target.parse_single_target viaDescend singleTargetBody orElse tokElse starNameProd
  rw [single_group_eq]
  rfl

theorem single_target_body : Spec.pythonGrammar.body .single_target =
    .choice ([passAlt .single_subscript_attribute_target, .seq [.tok .Name]] ++
      [.seq [.tok .Lpar, .ref .single_target, .tok .Rpar]]) := rfl

theorem single_target_not_leftRec :
    Spec.pythonGrammar.leftRec .single_target = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem single_target_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hSS : RuleSpec toks src .single_subscript_attribute_target
      target.parse_single_subscript_attribute_target x)
    (hT : RuleSpec toks src .single_target target.parse_single_target x) :
    RawSpec toks src .single_target singleTargetBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold singleTargetBody
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have c2 := last_spec toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ (specSrc src) (specToks toks) .single_target pos.val)
    (paren_gen_alt toks src seeds .single_target .single_target 2 _
      (fun p q a b v => by
        simp [grammar_action, Spec.spineAction,
          Spec.singleTargetAction])
      pos x _ hf hfit he hp hT)
  have c1 := tok_else_spec toks src seeds pos x .Name kind_name (by simp [Spec.isLayoutKind])
    starNameProd (fun sp => .name .Store sp) _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ (specSrc src) (specToks toks) .single_target pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      simp [grammar_action, Spec.spineAction,
        Spec.singleTargetAction, tokSpan_spec toks pos.val hp], hm'⟩)
    (starName_prod toks) c2
  have c0 := orElse_spec toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ (specSrc src) (specToks toks) .single_target pos.val)
    (cx_mono (specSrc src) (specToks toks) pos.val _)
    (pass_alt toks src seeds .single_target .single_subscript_attribute_target 0 _ pos x _
      (fun q v => by
        simp [grammar_action, Spec.spineAction,
          Spec.singleTargetAction, Spec.passOn])
      (SeedsFit.lower hfit (by decide)) he hp hf hSS) c1
  refine raw_of_alt toks src seeds .single_target _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run _ _ .single_target pos.val [passAlt .single_subscript_attribute_target, .seq [.tok .Name]]
    (.seq [.tok .Lpar, .ref .single_target, .tok .Rpar])
    (single_target_not_leftRec) (single_target_body) n]
  rfl

theorem parse_single_target_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hSS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .single_subscript_attribute_target
      target.parse_single_subscript_attribute_target c)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec toks src .single_target target.parse_single_target c) :
    RuleSpec toks src .single_target target.parse_single_target b := by
  rw [parse_single_target_eq]
  exact desc_rule_step toks src .single_target singleTargetBody b
    (fun c hc => single_target_raw_step toks src hr c (hSS c hc) (hT c hc))

end seedbed_python.parser
