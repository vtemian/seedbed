import Proofs.Parser.ParamMaybe
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def noDefaultBodyK (K : FollowKit) (fParam : RuleFn) (f0 f1 : K.F) : RuleFn :=
  orElse (thenK K fParam f0) (thenK K fParam f1)

def withDefaultBodyK (K : FollowKit) (fParam : RuleFn) (f0 f1 : K.F) : PairFnT NameDefaultPair :=
  orElseG (defaultThenK K fParam f0) (defaultThenK K fParam f1)

def maybeBodyK (K : FollowKit) (fParam : RuleFn) (f0 f1 : K.F) : PairFnT NameDefaultPair :=
  orElseG (maybeThenK K fParam f0) (maybeThenK K fParam f1)

structure NoDefaultFam where
  K : FollowKit
  f0 : K.F
  f1 : K.F
  rParam : Spec.Rule
  rNoDefault : Spec.Rule
  fParam : RuleFn
  fNoDefault : RuleFn
  noDefault_eq : fNoDefault = viaDescend (noDefaultBodyK K fParam f0 f1)
  noDefault_body : ∀ st : Spec.Stubs, (Spec.grammar st).body rNoDefault =
    .choice ([.seq (.ref rParam :: K.pegs f0)] ++ [.seq (.ref rParam :: K.pegs f1)])
  noDefault_leftRec : ∀ st : Spec.Stubs, (Spec.grammar st).leftRec rNoDefault = false
  noDefault_act0 : ∀ (st : Spec.Stubs) src toks p q e v, (Spec.grammar st).action src toks rNoDefault p q
    (.alt 0 (.seq (.val (.node v) :: K.tails f0 e))) = .node v
  noDefault_act1 : ∀ (st : Spec.Stubs) src toks p q e v, (Spec.grammar st).action src toks rNoDefault p q
    (.alt 1 (.seq (.val (.node v) :: K.tails f1 e))) = .node v
  noDefault_rank : rank rParam < rank rNoDefault

namespace NoDefaultFam
variable (F : NoDefaultFam)

theorem noDefault_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize) (hP : RuleSpec st toks src F.rParam F.fParam x) :
    RawSpec st toks src F.rNoDefault (noDefaultBodyK F.K F.fParam F.f0 F.f1) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold noDefaultBodyK
  refine raw_of_alt st toks src seeds F.rNoDefault _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (.seq (.ref F.rParam :: F.K.pegs F.f0)))
      (then_follow_alt_k F.K st toks src seeds F.rNoDefault F.rParam 0 _ F.f0 pos x
        (fun q e v => F.noDefault_act0 st _ _ pos.val q e v)
        _ (SeedsFit.lower hfit F.noDefault_rank) he hp (by scalar_tac) hP)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (then_follow_alt_k F.K st toks src seeds F.rNoDefault F.rParam 1 _ F.f1 pos x
          (fun q e v => F.noDefault_act1 st _ _ pos.val q e v)
          _ (SeedsFit.lower hfit F.noDefault_rank) he hp (by scalar_tac) hP)))
  rw [chain_run st _ _ F.rNoDefault pos.val [.seq (.ref F.rParam :: F.K.pegs F.f0)]
    (.seq (.ref F.rParam :: F.K.pegs F.f1)) (F.noDefault_leftRec st) (F.noDefault_body st) n]
  rfl

theorem noDefault_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src F.rParam F.fParam c) :
    RuleSpec st toks src F.rNoDefault F.fNoDefault b := by
  rw [F.noDefault_eq]
  exact desc_rule_step st toks src F.rNoDefault _ b (fun c hc => F.noDefault_raw_step st toks src c (hP c hc))

end NoDefaultFam

structure ParamFam extends NoDefaultFam where
  rWith : Spec.Rule
  rMaybe : Spec.Rule
  fWith : PairFnT NameDefaultPair
  fMaybe : PairFnT NameDefaultPair
  with_eq : fWith = viaDescendG (withDefaultBodyK K fParam f0 f1)
  maybe_eq : fMaybe = viaDescendG (maybeBodyK K fParam f0 f1)
  with_body : ∀ st : Spec.Stubs, (Spec.grammar st).body rWith =
    .choice ([defaultAltK K rParam f0] ++ [defaultAltK K rParam f1])
  maybe_body : ∀ st : Spec.Stubs, (Spec.grammar st).body rMaybe =
    .choice ([maybeAltK K rParam f0] ++ [maybeAltK K rParam f1])
  with_leftRec : ∀ st : Spec.Stubs, (Spec.grammar st).leftRec rWith = false
  maybe_leftRec : ∀ st : Spec.Stubs, (Spec.grammar st).leftRec rMaybe = false
  with_act0 : ∀ (st : Spec.Stubs) src toks p q a d e, (Spec.grammar st).action src toks rWith p q
    (.alt 0 (.seq (.val (.node a) :: .val (.node d) :: K.tails f0 e))) = .param a (some d)
  with_act1 : ∀ (st : Spec.Stubs) src toks p q a d e, (Spec.grammar st).action src toks rWith p q
    (.alt 1 (.seq (.val (.node a) :: .val (.node d) :: K.tails f1 e))) = .param a (some d)
  maybe_act0 : ∀ (st : Spec.Stubs) src toks p q a d e, (Spec.grammar st).action src toks rMaybe p q
    (.alt 0 (.seq (.val (.node a) :: d :: K.tails f0 e))) = .param a (Spec.optNode d)
  maybe_act1 : ∀ (st : Spec.Stubs) src toks p q a d e, (Spec.grammar st).action src toks rMaybe p q
    (.alt 1 (.seq (.val (.node a) :: d :: K.tails f1 e))) = .param a (Spec.optNode d)
  with_rank_param : rank rParam < rank rWith
  with_rank_default : rank .default < rank rWith
  maybe_rank_param : rank rParam < rank rMaybe
  maybe_rank_default : rank .default < rank rMaybe

namespace ParamFam
variable (F : ParamFam)

theorem with_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hP : RuleSpec st toks src F.rParam F.fParam x)
    (hD : RuleSpec st toks src .default parameter.parse_default x) :
    RawSpecG st toks src F.rWith (withDefaultBodyK F.K F.fParam F.f0 F.f1) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold withDefaultBodyK
  refine raw_of_altG st toks src seeds F.rWith _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (defaultAltK F.K F.rParam F.f0))
      (default_then_alt_k F.K F.fParam F.rParam st toks src seeds F.rWith 0 F.f0 pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit F.with_rank_param)
        (fun e he' => by
          rcases Nat.eq_or_lt_of_le he' with h | h
          · rw [← h]; exact SeedsFit.lower hfit F.with_rank_default
          · exact SeedsFit.later hfit (by scalar_tac))
        (fun q a d e => F.with_act0 st _ _ pos.val q a d e) hP hD)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (default_then_alt_k F.K F.fParam F.rParam st toks src seeds F.rWith 1 F.f1 pos x _ (by scalar_tac) he hp
          (SeedsFit.lower hfit F.with_rank_param)
          (fun e he' => by
            rcases Nat.eq_or_lt_of_le he' with h | h
            · rw [← h]; exact SeedsFit.lower hfit F.with_rank_default
            · exact SeedsFit.later hfit (by scalar_tac))
          (fun q a d e => F.with_act1 st _ _ pos.val q a d e) hP hD)))
  rw [chain_run st _ _ F.rWith pos.val [defaultAltK F.K F.rParam F.f0] (defaultAltK F.K F.rParam F.f1)
    (F.with_leftRec st) (F.with_body st) n]
  rfl

theorem with_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src F.rParam F.fParam c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src F.rWith F.fWith b := by
  rw [F.with_eq]
  exact desc_g_step st toks src F.rWith _ b
    (fun c hc => F.with_raw_step st toks src c (hP c hc) (hD c hc))

theorem maybe_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hP : RuleSpec st toks src F.rParam F.fParam x)
    (hD : RuleSpec st toks src .default parameter.parse_default x) :
    RawSpecG st toks src F.rMaybe (maybeBodyK F.K F.fParam F.f0 F.f1) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold maybeBodyK
  refine raw_of_altG st toks src seeds F.rMaybe _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (maybeAltK F.K F.rParam F.f0))
      (maybe_then_alt_k F.K F.fParam F.rParam st toks src seeds F.rMaybe 0 F.f0 pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit F.maybe_rank_param)
        (fun e he' => by
          rcases Nat.eq_or_lt_of_le he' with h | h
          · rw [← h]; exact SeedsFit.lower hfit F.maybe_rank_default
          · exact SeedsFit.later hfit (by scalar_tac))
        (fun q a d e => F.maybe_act0 st _ _ pos.val q a d e) hP hD)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (maybe_then_alt_k F.K F.fParam F.rParam st toks src seeds F.rMaybe 1 F.f1 pos x _ (by scalar_tac) he hp
          (SeedsFit.lower hfit F.maybe_rank_param)
          (fun e he' => by
            rcases Nat.eq_or_lt_of_le he' with h | h
            · rw [← h]; exact SeedsFit.lower hfit F.maybe_rank_default
            · exact SeedsFit.later hfit (by scalar_tac))
          (fun q a d e => F.maybe_act1 st _ _ pos.val q a d e) hP hD)))
  rw [chain_run st _ _ F.rMaybe pos.val [maybeAltK F.K F.rParam F.f0] (maybeAltK F.K F.rParam F.f1)
    (F.maybe_leftRec st) (F.maybe_body st) n]
  rfl

theorem maybe_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src F.rParam F.fParam c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src F.rMaybe F.fMaybe b := by
  rw [F.maybe_eq]
  exact desc_g_step st toks src F.rMaybe _ b
    (fun c hc => F.maybe_raw_step st toks src c (hP c hc) (hD c hc))

end ParamFam

end seedbed_python.parser
