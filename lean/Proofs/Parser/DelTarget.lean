import Proofs.Parser.DelTAtom
import Proofs.Parser.StarTwsa
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem del_target_raw_eq : target.del_target_raw =
    orElse (attrBody .Del) (orElse (subBody .Del) target.parse_del_t_atom) := by
  funext src s pos x
  unfold target.del_target_raw orElse
  simp only [attribute_eq', subscript_eq']
  rfl

theorem parse_del_target_eq : target.parse_del_target = viaDescend (memoBody .DelTarget) := by
  funext src s pos x
  unfold target.parse_del_target viaDescend memoBody
  rfl

theorem del_target_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .DelTarget = target.del_target_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem del_target_body (st : Spec.Stubs) : (Spec.grammar st).body .del_target =
    .choice ([attrAlt, subAlt] ++ [passAlt .del_t_atom]) := rfl

theorem del_target_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .del_target = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem del_target_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .t_primary target.parse_t_primary x)
    (hL : LookaheadSpec st toks src x)
    (hS : RuleSpec st toks src .slices expression.parse_slices x)
    (hA : RuleSpec st toks src .del_t_atom target.parse_del_t_atom x) :
    RawSpec st toks src .del_target target.del_target_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [del_target_raw_eq]
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have hlater : ∀ M q, pos.val < q → SeedsFit M seeds q := fun M q hq => SeedsFit.later hfit hq
  have c2 := last_spec st toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ st (specSrc src) (specToks toks) .del_target pos.val)
    (pass_alt st toks src seeds .del_target .del_t_atom 2 _ pos x _
      (fun q v => by
        simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.delTargetAction, Spec.passOn])
      (SeedsFit.lower hfit (by decide)) he hp hf hA)
  have c1 := orElse_spec st toks src seeds pos x (subBody .Del) _ _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .del_target pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val subAlt)
    (ref_then_spec st toks src seeds .t_primary target.parse_t_primary pos x _ (subTail2 .Del) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (sub_tail2_spec st toks src seeds pos x _ he hr hf hS hL .Del
        .del_target
        (fun tk p q k j a b => by
          simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.delTargetAction, Spec.attributeSubscriptAction]))) c2
  have c0 := orElse_spec st toks src seeds pos x (attrBody .Del) _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .del_target pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val attrAlt)
    (ref_then_spec st toks src seeds .t_primary target.parse_t_primary pos x _ (attrTail2 .Del) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (attr_tail2_spec st toks src seeds pos x _ he hr hf hL .Del
        .del_target
        (fun tk p q k i a => by
          simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.delTargetAction, Spec.attributeSubscriptAction]))) c1
  refine raw_of_alt st toks src seeds .del_target _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .del_target pos.val [attrAlt, subAlt] (passAlt .del_t_atom)
    (del_target_not_leftRec st) (del_target_body st) n]
  rfl

theorem parse_del_target_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .t_primary target.parse_t_primary c)
    (hL : ∀ c, c.val + 1 = b.val → LookaheadSpec st toks src c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .slices expression.parse_slices c)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .del_t_atom target.parse_del_t_atom c) :
    RuleSpec st toks src .del_target target.parse_del_target b := by
  rw [parse_del_target_eq]
  exact memo_rule_step st toks src .DelTarget target.del_target_raw del_target_dispatch_eq b
    (fun c hc => del_target_raw_step st toks src hr c (hP c hc) (hL c hc) (hS c hc) (hA c hc))

end seedbed_python.parser
