import Proofs.Parser.LambdaDefaultThen
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def withDefaultBody : PairFnT NameDefaultPair := orElseG (defaultThen .Comma) (defaultThen .Colon)

theorem parse_lambda_param_with_default_eq :
    lambda.parse_lambda_param_with_default = viaDescendG withDefaultBody := by
  funext src s pos x
  unfold lambda.parse_lambda_param_with_default viaDescendG withDefaultBody orElseG
  simp only [param_default_then_eq]
  refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
  funext r
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    refine congrArg (fun k => Std.bind (defaultThen .Comma src s pos val) k) ?_
    funext p
    obtain ⟨r1, s1⟩ := p
    dsimp only [uncurry]
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
    funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue val1 => cases val1 <;> rfl

theorem lambda_param_with_default_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_param_with_default =
      .choice ([defaultAlt .Comma] ++ [defaultAlt .Colon]) := rfl

theorem lambda_param_with_default_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_param_with_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_param_with_default_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (i : Nat) (follow : lambda.Follow) (hi : i = (match follow with | .Comma => 0 | .Colon => 1))
    (a d : Spec.Node) (e : Nat) :
    (Spec.grammar st).action src toks .lambda_param_with_default p q
      (.alt i (.seq [.val (.node a), .val (.node d), followTail follow e])) = .param a (some d) := by
  subst hi
  cases follow <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamWithDefaultAction, followTail]

theorem lambda_param_with_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hP : RuleSpec st toks src .lambda_param lambda.parse_lambda_param x)
    (hD : RuleSpec st toks src .default parameter.parse_default x) :
    RawSpecG st toks src .lambda_param_with_default withDefaultBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold withDefaultBody
  refine raw_of_altG st toks src seeds .lambda_param_with_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (defaultAlt .Comma))
      (default_then_alt st toks src seeds .lambda_param_with_default 0 .Comma pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit (by simp [rank]))
        (fun e he' => by
          rcases Nat.eq_or_lt_of_le he' with h | h
          · rw [← h]; exact SeedsFit.lower hfit (by simp [rank])
          · exact SeedsFit.later hfit (by scalar_tac))
        (fun q a d e => lambda_param_with_default_action st _ _ pos.val q 0 .Comma rfl a d e) hP hD)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (default_then_alt st toks src seeds .lambda_param_with_default 1 .Colon pos x _ (by scalar_tac) he hp
          (SeedsFit.lower hfit (by simp [rank]))
          (fun e he' => by
            rcases Nat.eq_or_lt_of_le he' with h | h
            · rw [← h]; exact SeedsFit.lower hfit (by simp [rank])
            · exact SeedsFit.later hfit (by scalar_tac))
          (fun q a d e => lambda_param_with_default_action st _ _ pos.val q 1 .Colon rfl a d e) hP hD)))
  rw [chain_run st _ _ .lambda_param_with_default pos.val [defaultAlt .Comma] (defaultAlt .Colon)
    (lambda_param_with_default_not_leftRec st) (lambda_param_with_default_body st) n]
  rfl

theorem parse_lambda_param_with_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .lambda_param lambda.parse_lambda_param c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default b := by
  rw [parse_lambda_param_with_default_eq]
  exact desc_g_step st toks src .lambda_param_with_default withDefaultBody b
    (fun c hc => lambda_param_with_default_raw_step st toks src c (hP c hc) (hD c hc))

end seedbed_python.parser
