import Proofs.Parser.ParamDefFam
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem def_param_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : parameter.Follow) :
    parameter.param_default_then src s pos b follow =
      defaultThenK defKit parameter.parse_param follow src s pos b := by
  unfold parameter.param_default_then defaultThenK
  rfl

theorem def_param_maybe_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize)
    (follow : parameter.Follow) :
    parameter.param_maybe_default_then src s pos b follow =
      maybeThenK defKit parameter.parse_param follow src s pos b := by
  unfold parameter.param_maybe_default_then maybeThenK maybeTailK
  rfl

def paramNoDefaultFam : NoDefaultFam where
  K := defKit
  f0 := .Comma
  f1 := .Rpar
  rParam := .param
  rNoDefault := .param_no_default
  fParam := parameter.parse_param
  fNoDefault := parameter.parse_param_no_default
  noDefault_eq := by
    funext src s pos x
    unfold parameter.parse_param_no_default viaDescend noDefaultBodyK orElse thenK
    rfl
  noDefault_body := fun _ => rfl
  noDefault_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  noDefault_act0 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramNoDefaultAction, defKit]
  noDefault_act1 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramNoDefaultAction, defKit]
  noDefault_rank := by decide

def paramStarNoDefaultFam : NoDefaultFam where
  K := defKit
  f0 := .Comma
  f1 := .Rpar
  rParam := .param_star_annotation
  rNoDefault := .param_no_default_star_annotation
  fParam := parameter.parse_param_star_annotation
  fNoDefault := parameter.parse_param_no_default_star_annotation
  noDefault_eq := by
    funext src s pos x
    unfold parameter.parse_param_no_default_star_annotation viaDescend noDefaultBodyK orElse thenK
    rfl
  noDefault_body := fun _ => rfl
  noDefault_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  noDefault_act0 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramNoDefaultAction, defKit]
  noDefault_act1 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.paramNoDefaultAction, defKit]
  noDefault_rank := by decide

def paramFam : ParamFam :=
  { paramNoDefaultFam with
    rWith := .param_with_default
    rMaybe := .param_maybe_default
    fWith := parameter.parse_param_with_default
    fMaybe := parameter.parse_param_maybe_default
    with_eq := by
      funext src s pos x
      unfold parameter.parse_param_with_default viaDescendG withDefaultBodyK orElseG
      simp only [def_param_default_then_eq]
      refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
      funext r
      refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
      funext cf
      cases cf with
      | Break residual => rfl
      | Continue val =>
        refine congrArg (fun k => Std.bind (defaultThenK defKit parameter.parse_param .Comma src s pos val) k) ?_
        funext p
        obtain ⟨r1, s1⟩ := p
        dsimp only [uncurry]
        refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
        funext cf1
        cases cf1 with
        | Break residual => rfl
        | Continue val1 => cases val1 <;> rfl
    maybe_eq := by
      funext src s pos x
      unfold parameter.parse_param_maybe_default viaDescendG maybeBodyK orElseG
      simp only [def_param_maybe_default_then_eq]
      refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
      funext r
      refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
      funext cf
      cases cf with
      | Break residual => rfl
      | Continue val =>
        refine congrArg (fun k => Std.bind (maybeThenK defKit parameter.parse_param .Comma src s pos val) k) ?_
        funext p
        obtain ⟨r1, s1⟩ := p
        dsimp only [uncurry]
        refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
        funext cf1
        cases cf1 with
        | Break residual => rfl
        | Continue val1 => cases val1 <;> rfl
    with_body := fun _ => rfl
    maybe_body := fun _ => rfl
    with_leftRec := fun st => by
      simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
    maybe_leftRec := fun st => by
      simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
    with_act0 := fun st src toks p q a d e => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.paramWithDefaultAction, defKit, paramNoDefaultFam]
    with_act1 := fun st src toks p q a d e => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.paramWithDefaultAction, defKit, paramNoDefaultFam]
    maybe_act0 := fun st src toks p q a d e => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.paramMaybeDefaultAction, defKit, paramNoDefaultFam]
    maybe_act1 := fun st src toks p q a d e => by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.paramMaybeDefaultAction, defKit, paramNoDefaultFam]
    with_rank_param := by decide
    with_rank_default := by decide
    maybe_rank_param := by decide
    maybe_rank_default := by decide }

theorem parse_param_no_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .param parameter.parse_param c) :
    RuleSpec st toks src .param_no_default parameter.parse_param_no_default b :=
  paramFam.noDefault_step st toks src b hr hP

theorem parse_param_no_default_star_annotation_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .param_star_annotation parameter.parse_param_star_annotation c) :
    RuleSpec st toks src .param_no_default_star_annotation
      parameter.parse_param_no_default_star_annotation b :=
  paramStarNoDefaultFam.noDefault_step st toks src b hr hP

theorem parse_param_with_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .param parameter.parse_param c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src .param_with_default parameter.parse_param_with_default b :=
  paramFam.with_step st toks src b hr hP hD

theorem parse_param_maybe_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .param parameter.parse_param c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src .param_maybe_default parameter.parse_param_maybe_default b :=
  paramFam.maybe_step st toks src b hr hP hD

end seedbed_python.parser
