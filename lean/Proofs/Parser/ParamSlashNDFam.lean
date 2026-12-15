import Proofs.Parser.ParamSlashNDRule
import Proofs.Parser.ParamDefFam
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashBodyK (K : FollowKit) (fLoop : LoopFn) (f0 f1 : K.F) : ListFn :=
  orElseV (slashThenK K fLoop f0) (slashThenK K fLoop f1)

structure SlashNDFam where
  K : FollowKit
  f0 : K.F
  f1 : K.F
  rP : Spec.Rule
  rS : Spec.Rule
  fP : RuleFn
  fLoop : LoopFn
  fS : ListFn
  loop_eq : ∀ src s y q, fLoop src s y q = ndLoopBody fP fLoop src s y q
  slash_eq : fS = viaDescendL (slashBodyK K fLoop f0 f1)
  slash_body : Spec.pythonGrammar.body rS =
    .choice ([slashAltK K rP f0] ++ [slashAltK K rP f1])
  slash_leftRec : Spec.pythonGrammar.leftRec rS = false
  slash_act0 : ∀ src toks p q items e1 e2, Spec.pythonGrammar.action src toks rS p q
    (.alt 0 (.seq ([.list items, .tok e1] ++ K.tails f0 e2))) = .nodes (Spec.nodesOf items)
  slash_act1 : ∀ src toks p q items e1 e2, Spec.pythonGrammar.action src toks rS p q
    (.alt 1 (.seq ([.list items, .tok e1] ++ K.tails f1 e2))) = .nodes (Spec.nodesOf items)
  slash_rank : rank rP < rank rS

namespace SlashNDFam
variable (F : SlashNDFam)

theorem slash_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hP : RuleSpec toks src F.rP F.fP x) :
    RawSpecL toks src F.rS (slashBodyK F.K F.fLoop F.f0 F.f1) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold slashBodyK
  refine raw_of_altV toks src seeds F.rS _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseV_spec toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (slashAltK F.K F.rP F.f0))
      (slash_then_altK F.K F.rP F.rS F.fP F.fLoop F.loop_eq F.slash_rank toks src seeds 0 F.f0 pos x _
        (by scalar_tac) hr he hp hfit (fun q items e1 e2 => F.slash_act0 _ _ pos.val q items e1 e2) hP)
      (last_specV toks src seeds pos x _ _ _ 1 _
        (slash_then_altK F.K F.rP F.rS F.fP F.fLoop F.loop_eq F.slash_rank toks src seeds 1 F.f1 pos x _
          (by scalar_tac) hr he hp hfit (fun q items e1 e2 => F.slash_act1 _ _ pos.val q items e1 e2) hP)))
  rw [chain_run _ _ F.rS pos.val [slashAltK F.K F.rP F.f0] (slashAltK F.K F.rP F.f1)
    (F.slash_leftRec) (F.slash_body) n]
  rfl

theorem slash_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec toks src F.rP F.fP c) :
    ListSpec toks src F.rS F.fS b := by
  rw [F.slash_eq]
  exact desc_list_step toks src F.rS _ b (fun c hc => F.slash_raw_step toks src hr c (hP c hc))

end SlashNDFam

def defSlashKit : FollowKit where
  F := parameter.Follow
  follows := parameter.follows
  width := parameter.Follow.width
  kind := defFollowKind
  pegs := fun f => match f with
    | .Comma => [.tok .Comma]
    | .Rpar => [.ahead (.tok .Rpar)]
  tails := fun f e => match f with
    | .Comma => [.tok e]
    | .Rpar => [.empty]
  w := defFollowWidth
  w_le := defKit.w_le
  w_layout := defKit.w_layout
  follows_exact := defKit.follows_exact
  width_exact := defKit.width_exact
  pegs_exec := fun src toks n acc p f => by
    cases f
    · by_cases h : Spec.kindAt toks p = some .Comma <;>
        simp [SQ, Spec.execSeq, Spec.exec, defFollowKind, defFollowWidth, h]
    · by_cases h : Spec.kindAt toks p = some .Rpar <;>
        simp [SQ, Spec.execSeq, Spec.exec, defFollowKind, defFollowWidth, h, Spec.aheadRes]

theorem def_slash_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : parameter.Follow) :
    parameter.slash_no_default_then src s pos b follow =
      slashThenK defSlashKit parameter.repeat_param_no_default_loop follow src s pos b := by
  unfold parameter.slash_no_default_then slashThenK parameter.repeat_param_no_default
  rfl

def slashNDFam : SlashNDFam where
  K := defSlashKit
  f0 := .Comma
  f1 := .Rpar
  rP := .param_no_default
  rS := .slash_no_default
  fP := parameter.parse_param_no_default
  fLoop := parameter.repeat_param_no_default_loop
  fS := parameter.parse_slash_no_default
  loop_eq := fun src s y q => by
    rw [parameter.repeat_param_no_default_loop]
    rfl
  slash_eq := by
    funext src s pos x
    unfold parameter.parse_slash_no_default viaDescendL slashBodyK orElseV
    simp only [def_slash_then_eq]
    rfl
  slash_body := rfl
  slash_leftRec := by
    simp [grammar_leftRec, Spec.Rule.leftRecursive]
  slash_act0 := fun src toks p q items e1 e2 => by
    simp [grammar_action, Spec.spineAction,
      Spec.paramSlashNoDefaultAction, defSlashKit]
  slash_act1 := fun src toks p q items e1 e2 => by
    simp [grammar_action, Spec.spineAction,
      Spec.paramSlashNoDefaultAction, defSlashKit]
  slash_rank := by decide

theorem parse_slash_no_default_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .param_no_default parameter.parse_param_no_default c) :
    ListSpec toks src .slash_no_default parameter.parse_slash_no_default b :=
  slashNDFam.slash_step toks src b hr hP

end seedbed_python.parser
