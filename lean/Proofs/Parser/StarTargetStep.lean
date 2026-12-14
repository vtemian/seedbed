import Proofs.Parser.StarTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starred_eq' : target.starred_target = starredFn := by
  funext src s pos x
  unfold target.starred_target starredFn
  rfl

theorem star_target_raw_eq : target.star_target_raw = orElse starredFn target.parse_target_with_star_atom := by
  funext src s pos x
  unfold target.star_target_raw orElse
  rw [starred_eq']
  rfl

theorem parse_star_target_eq : target.parse_star_target = viaDescend (memoBody .StarTarget) := by
  funext src s pos x
  unfold target.parse_star_target viaDescend memoBody
  rfl

theorem star_target_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .StarTarget = target.star_target_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem star_target_body (st : Spec.Stubs) : (Spec.grammar st).body .star_target =
    .choice ([starredAlt] ++ [passAlt .target_with_star_atom]) := rfl

theorem star_target_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .star_target = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_target_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_target target.parse_star_target x)
    (hT : RuleSpec st toks src .target_with_star_atom target.parse_target_with_star_atom x) :
    RawSpec st toks src .star_target target.star_target_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [star_target_raw_eq]
  refine raw_of_alt st toks src seeds .star_target _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x starredFn _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val starredAlt)
      (starred_alt st toks src seeds pos x _ hfit he hr hp (by scalar_tac) hS)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .star_target .target_with_star_atom 1 _ pos x _
        (fun q v => by
          simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.starTargetAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hT)))
  rw [chain_run st _ _ .star_target pos.val [starredAlt] (passAlt .target_with_star_atom)
    (star_target_not_leftRec st) (star_target_body st) n]
  rfl

theorem parse_star_target_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_target target.parse_star_target c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .target_with_star_atom target.parse_target_with_star_atom c) :
    RuleSpec st toks src .star_target target.parse_star_target b := by
  rw [parse_star_target_eq]
  exact memo_rule_step st toks src .StarTarget target.star_target_raw star_target_dispatch_eq b
    (fun c hc => star_target_raw_step st toks src hr c (hS c hc) (hT c hc))

end seedbed_python.parser
