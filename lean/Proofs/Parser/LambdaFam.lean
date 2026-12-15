import Proofs.Parser.ParamFam
import Proofs.Parser.LambdaDefaultThen
import Proofs.Parser.LambdaMaybeDefault
import Proofs.Parser.LambdaFollowAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def lambdaFam : ParamFam where
  K := lambdaKit
  f0 := .Comma
  f1 := .Colon
  rParam := .lambda_param
  rNoDefault := .lambda_param_no_default
  rWith := .lambda_param_with_default
  rMaybe := .lambda_param_maybe_default
  fParam := lambda.parse_lambda_param
  fNoDefault := lambda.parse_lambda_param_no_default
  fWith := lambda.parse_lambda_param_with_default
  fMaybe := lambda.parse_lambda_param_maybe_default
  noDefault_eq := by
    funext src s pos x
    unfold lambda.parse_lambda_param_no_default viaDescend noDefaultBodyK orElse thenK
    rfl
  with_eq := by
    funext src s pos x
    unfold lambda.parse_lambda_param_with_default viaDescendG withDefaultBodyK orElseG
    simp only [param_default_then_eq]
    refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
    funext r
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
    funext cf
    cases cf with
    | Break residual => rfl
    | Continue val =>
      refine congrArg (fun k => Std.bind (defaultThenK lambdaKit lambda.parse_lambda_param .Comma src s pos val) k) ?_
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
    unfold lambda.parse_lambda_param_maybe_default viaDescendG maybeBodyK orElseG
    simp only [param_maybe_default_then_eq]
    refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
    funext r
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
    funext cf
    cases cf with
    | Break residual => rfl
    | Continue val =>
      refine congrArg (fun k => Std.bind (maybeThenK lambdaKit lambda.parse_lambda_param .Comma src s pos val) k) ?_
      funext p
      obtain ⟨r1, s1⟩ := p
      dsimp only [uncurry]
      refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
      funext cf1
      cases cf1 with
      | Break residual => rfl
      | Continue val1 => cases val1 <;> rfl
  noDefault_body := fun _ => rfl
  with_body := fun _ => rfl
  maybe_body := fun _ => rfl
  noDefault_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  with_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  maybe_leftRec := fun st => by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
  noDefault_act0 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamNoDefaultAction, lambdaKit, followTail]
  noDefault_act1 := fun st src toks p q e v => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamNoDefaultAction, lambdaKit, followTail]
  with_act0 := fun st src toks p q a d e => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamWithDefaultAction, lambdaKit, followTail]
  with_act1 := fun st src toks p q a d e => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamWithDefaultAction, lambdaKit, followTail]
  maybe_act0 := fun st src toks p q a d e => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamMaybeDefaultAction, lambdaKit, followTail]
  maybe_act1 := fun st src toks p q a d e => by
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamMaybeDefaultAction, lambdaKit, followTail]
  noDefault_rank := by decide
  with_rank_param := by decide
  with_rank_default := by decide
  maybe_rank_param := by decide
  maybe_rank_default := by decide

end seedbed_python.parser
