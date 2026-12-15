import Proofs.Parser.StarTwsaSubSpec
import Proofs.Parser.StarTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem twsa_raw_eq : target.target_with_star_atom_raw =
    orElse (attrBody .Store) (orElse (subBody .Store) target.parse_star_atom) := by
  funext src s pos x
  unfold target.target_with_star_atom_raw orElse
  simp only [attribute_eq', subscript_eq']
  rfl

theorem parse_twsa_eq : target.parse_target_with_star_atom = viaDescend (memoBody .TargetWithStarAtom) := by
  funext src s pos x
  unfold target.parse_target_with_star_atom viaDescend memoBody
  rfl

theorem twsa_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .TargetWithStarAtom = target.target_with_star_atom_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem twsa_body : Spec.pythonGrammar.body .target_with_star_atom =
    .choice ([attrAlt, subAlt] ++ [passAlt .star_atom]) := rfl

theorem twsa_not_leftRec :
    Spec.pythonGrammar.leftRec .target_with_star_atom = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem twsa_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec toks src .t_primary target.parse_t_primary x)
    (hL : LookaheadSpec toks src x)
    (hS : RuleSpec toks src .slices expression.parse_slices x)
    (hA : RuleSpec toks src .star_atom target.parse_star_atom x) :
    RawSpec toks src .target_with_star_atom target.target_with_star_atom_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [twsa_raw_eq]
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have hlater : ∀ M q, pos.val < q → SeedsFit M seeds q := fun M q hq => SeedsFit.later hfit hq
  have c2 := last_spec toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ (specSrc src) (specToks toks) .target_with_star_atom pos.val)
    (pass_alt toks src seeds .target_with_star_atom .star_atom 2 _ pos x _
      (fun q v => by
        simp [grammar_action, Spec.spineAction,
          Spec.targetWithStarAtomAction, Spec.passOn])
      (SeedsFit.lower hfit (by decide)) he hp hf hA)
  have c1 := orElse_spec toks src seeds pos x (subBody .Store) _ _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ (specSrc src) (specToks toks) .target_with_star_atom pos.val)
    (cx_mono (specSrc src) (specToks toks) pos.val subAlt)
    (ref_then_spec toks src seeds .t_primary target.parse_t_primary pos x _ (subTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (sub_tail2_spec toks src seeds pos x _ he hr hf hS hL .Store .target_with_star_atom
        (fun tk p q k j a b => subActionHolds tk p q k j a b))) c2
  have c0 := orElse_spec toks src seeds pos x (attrBody .Store) _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ (specSrc src) (specToks toks) .target_with_star_atom pos.val)
    (cx_mono (specSrc src) (specToks toks) pos.val attrAlt)
    (ref_then_spec toks src seeds .t_primary target.parse_t_primary pos x _ (attrTail2 .Store) _ _ he hp hf
      (SeedsFit.lower hfit (by decide)) hlater hP (attr_tail2_spec toks src seeds pos x _ he hr hf hL .Store .target_with_star_atom
        (fun tk p q k i a => attrActionHolds tk p q k i a))) c1
  refine raw_of_alt toks src seeds .target_with_star_atom _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run _ _ .target_with_star_atom pos.val [attrAlt, subAlt] (passAlt .star_atom)
    (twsa_not_leftRec) (twsa_body) n]
  rfl

theorem parse_target_with_star_atom_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec toks src .t_primary target.parse_t_primary c)
    (hL : ∀ c, c.val + 1 = b.val → LookaheadSpec toks src c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .slices expression.parse_slices c)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec toks src .star_atom target.parse_star_atom c) :
    RuleSpec toks src .target_with_star_atom target.parse_target_with_star_atom b := by
  rw [parse_twsa_eq]
  exact memo_rule_step toks src .TargetWithStarAtom target.target_with_star_atom_raw twsa_dispatch_eq b
    (fun c hc => twsa_raw_step toks src hr c (hP c hc) (hL c hc) (hS c hc) (hA c hc))

end seedbed_python.parser
