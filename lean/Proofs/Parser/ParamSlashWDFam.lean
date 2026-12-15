import Proofs.Parser.ParamSlashWDRule
import Proofs.Parser.ParamSlashNDFam
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashDefBodyK (PK : PairSeqKit) (K : FollowKit) (fLoopN : LoopFn)
    (fLoopW : Slice U8 → Parser → Usize → PK.PS → Result (core.result.Result PK.PS error.ParseError × Parser))
    (f0 f1 : K.F) : PairFnT SlashWithDefault :=
  orElseG (slashDefThenK PK K fLoopN fLoopW f0) (slashDefThenK PK K fLoopN fLoopW f1)

structure SlashWDFam where
  PK : PairSeqKit
  K : FollowKit
  f0 : K.F
  f1 : K.F
  rP : Spec.Rule
  rW : Spec.Rule
  rS : Spec.Rule
  fPN : RuleFn
  fPW : PairFnT NameDefaultPair
  fLoopN : LoopFn
  fLoopW : Slice U8 → Parser → Usize → PK.PS → Result (core.result.Result PK.PS error.ParseError × Parser)
  fS : PairFnT SlashWithDefault
  loopN_eq : ∀ src s y q, fLoopN src s y q = ndLoopBody fPN fLoopN src s y q
  loopW_eq : ∀ src s y q, fLoopW src s y q = wdLoopBody PK fPW fLoopW src s y q
  slash_eq : fS = viaDescendG (slashDefBodyK PK K fLoopN fLoopW f0 f1)
  slash_body : ∀ st : Spec.Stubs, (Spec.grammar st).body rS =
    .choice ([slashDefAltK K rP rW f0] ++ [slashDefAltK K rP rW f1])
  slash_leftRec : ∀ st : Spec.Stubs, (Spec.grammar st).leftRec rS = false
  slash_act0 : ∀ (st : Spec.Stubs) src toks p q a b e1 e2, (Spec.grammar st).action src toks rS p q
    (.alt 0 (.seq ([.list a, .list b, .tok e1] ++ K.tails f0 e2))) =
      .slashDefaults (Spec.nodesOf a) (Spec.pairsOf b)
  slash_act1 : ∀ (st : Spec.Stubs) src toks p q a b e1 e2, (Spec.grammar st).action src toks rS p q
    (.alt 1 (.seq ([.list a, .list b, .tok e1] ++ K.tails f1 e2))) =
      .slashDefaults (Spec.nodesOf a) (Spec.pairsOf b)
  rank_p : rank rP < rank rS
  rank_w : rank rW < rank rS

namespace SlashWDFam
variable (F : SlashWDFam)

theorem fit (seeds : Seeds) (pos : Nat) (N : Spec.Rule)
    (hfit : SeedsFit F.rS seeds pos) (hN : rank N < rank F.rS) :
    ∀ e : Nat, pos ≤ e → SeedsFit N seeds e := by
  intro e he'
  rcases Nat.eq_or_lt_of_le he' with h | h
  · rw [← h]; exact SeedsFit.lower hfit hN
  · exact SeedsFit.later (SeedsFit.lower hfit hN) h

theorem slash_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src F.rP F.fPN x)
    (hW : SpecG st toks src F.rW F.fPW x) :
    RawSpecG st toks src F.rS (slashDefBodyK F.PK F.K F.fLoopN F.fLoopW F.f0 F.f1) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold slashDefBodyK
  refine raw_of_altG st toks src seeds F.rS _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (slashDefAltK F.K F.rP F.rW F.f0))
      (slash_def_then_altK F.PK F.K F.rP F.rW F.rS F.fPN F.fPW F.fLoopN F.fLoopW F.loopN_eq F.loopW_eq st
        toks src seeds 0 F.f0 pos x _ (by scalar_tac) hr he hp
        (F.fit seeds _ _ hfit F.rank_p) (F.fit seeds _ _ hfit F.rank_w)
        (fun q a b e1 e2 => F.slash_act0 st _ _ pos.val q a b e1 e2) hN hW)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (slash_def_then_altK F.PK F.K F.rP F.rW F.rS F.fPN F.fPW F.fLoopN F.fLoopW F.loopN_eq F.loopW_eq st
          toks src seeds 1 F.f1 pos x _ (by scalar_tac) hr he hp
          (F.fit seeds _ _ hfit F.rank_p) (F.fit seeds _ _ hfit F.rank_w)
          (fun q a b e1 e2 => F.slash_act1 st _ _ pos.val q a b e1 e2) hN hW)))
  rw [chain_run st _ _ F.rS pos.val [slashDefAltK F.K F.rP F.rW F.f0] (slashDefAltK F.K F.rP F.rW F.f1)
    (F.slash_leftRec st) (F.slash_body st) n]
  rfl

theorem slash_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec st toks src F.rP F.fPN c)
    (hW : ∀ c, c.val + 1 = b.val → SpecG st toks src F.rW F.fPW c) :
    SpecG st toks src F.rS F.fS b := by
  rw [F.slash_eq]
  exact desc_g_step st toks src F.rS _ b
    (fun c hc => F.slash_raw_step st toks src hr c (hN c hc) (hW c hc))

end SlashWDFam

@[reducible] def defPairKit : PairSeqKit where
  PS := parameter.PairSequence
  build := fun a b => ⟨a, b⟩
  items := fun q => q.items
  fin := fun q => q.«end»
  fin_build := fun _ _ => rfl
  items_build := fun _ _ => rfl

theorem def_slash_def_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : parameter.Follow) :
    parameter.slash_with_default_then src s pos b follow =
      slashDefThenK defPairKit defSlashKit parameter.repeat_param_no_default_loop
        parameter.repeat_param_with_default_loop follow src s pos b := by
  unfold parameter.slash_with_default_then slashDefThenK parameter.repeat_param_no_default
    parameter.repeat_param_with_default
  refine congrArg (fun k => Std.bind (parameter.repeat_param_no_default_loop src s b
    ⟨alloc.vec.Vec.new tree.NodeId, pos⟩) k) ?_
  funext p
  obtain ⟨r, s1⟩ := p
  dsimp only [uncurry]
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    refine congrArg (fun k => Std.bind (parameter.repeat_param_with_default_loop src s1 b
      ⟨alloc.vec.Vec.new NameDefaultPair, val.«end»⟩) k) ?_
    funext p
    obtain ⟨r1, s2⟩ := p
    dsimp only [uncurry]
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
    funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue val1 => rfl

def slashWDFam : SlashWDFam where
  PK := defPairKit
  K := defSlashKit
  f0 := .Comma
  f1 := .Rpar
  rP := .param_no_default
  rW := .param_with_default
  rS := .slash_with_default
  fPN := parameter.parse_param_no_default
  fPW := parameter.parse_param_with_default
  fLoopN := parameter.repeat_param_no_default_loop
  fLoopW := parameter.repeat_param_with_default_loop
  fS := parameter.parse_slash_with_default
  loopN_eq := fun src s y q => by
    rw [parameter.repeat_param_no_default_loop]
    rfl
  loopW_eq := fun src s y q => by
    unfold parameter.repeat_param_with_default_loop
    rfl
  slash_eq := by
    funext src s pos x
    unfold parameter.parse_slash_with_default viaDescendG slashDefBodyK orElseG
    simp only [def_slash_def_then_eq]
    refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
    funext r
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
    funext cf
    cases cf with
    | Break residual => rfl
    | Continue val =>
      refine congrArg (fun k => Std.bind (slashDefThenK defPairKit defSlashKit
        parameter.repeat_param_no_default_loop parameter.repeat_param_with_default_loop .Comma src s pos val) k) ?_
      funext p
      obtain ⟨r1, s1⟩ := p
      dsimp only [uncurry]
      refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
      funext cf1
      cases cf1 with
      | Break residual => rfl
      | Continue val1 => cases val1 <;> rfl
  slash_body := fun _ => rfl
  slash_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  slash_act0 := fun st src toks p q a b e1 e2 => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramSlashWithDefaultAction, defSlashKit]
  slash_act1 := fun st src toks p q a b e1 e2 => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramSlashWithDefaultAction, defSlashKit]
  rank_p := by decide
  rank_w := by decide

theorem parse_slash_with_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .param_no_default parameter.parse_param_no_default c)
    (hW : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .param_with_default parameter.parse_param_with_default c) :
    SpecG st toks src .slash_with_default parameter.parse_slash_with_default b :=
  slashWDFam.slash_step st toks src b hr hN hW

end seedbed_python.parser
