import Proofs.Parser.LambdaMaybeAlt
import Proofs.Parser.LambdaDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def maybeBody : PairFnT NameDefaultPair := orElseG (maybeThen .Comma) (maybeThen .Colon)

theorem parse_lambda_param_maybe_default_eq :
    lambda.parse_lambda_param_maybe_default = viaDescendG maybeBody := by
  funext src s pos x
  unfold lambda.parse_lambda_param_maybe_default viaDescendG maybeBody orElseG
  simp only [param_maybe_default_then_eq]
  refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
  funext r
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    refine congrArg (fun k => Std.bind (maybeThen .Comma src s pos val) k) ?_
    funext p
    obtain ⟨r1, s1⟩ := p
    dsimp only [uncurry]
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
    funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue val1 => cases val1 <;> rfl

theorem lambda_param_maybe_default_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_param_maybe_default =
      .choice ([maybeAlt .Comma] ++ [maybeAlt .Colon]) := rfl

theorem lambda_param_maybe_default_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_param_maybe_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_param_maybe_default_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (i : Nat) (follow : lambda.Follow) (hi : i = (match follow with | .Comma => 0 | .Colon => 1))
    (a : Spec.Node) (d : Spec.PTree Spec.Value) (e : Nat) :
    (Spec.grammar st).action src toks .lambda_param_maybe_default p q
      (.alt i (.seq [.val (.node a), d, followTail follow e])) = .param a (Spec.optNode d) := by
  subst hi
  cases follow <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaParamMaybeDefaultAction, followTail]

theorem lambda_param_maybe_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hP : RuleSpec st toks src .lambda_param lambda.parse_lambda_param x)
    (hD : RuleSpec st toks src .default parameter.parse_default x) :
    RawSpecG st toks src .lambda_param_maybe_default maybeBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold maybeBody
  refine raw_of_altG st toks src seeds .lambda_param_maybe_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (maybeAlt .Comma))
      (maybe_then_alt st toks src seeds .lambda_param_maybe_default 0 .Comma pos x _ (by scalar_tac) he hp
        (SeedsFit.lower hfit (by simp [rank]))
        (fun e he' => by
          rcases Nat.eq_or_lt_of_le he' with h | h
          · rw [← h]; exact SeedsFit.lower hfit (by simp [rank])
          · exact SeedsFit.later hfit (by scalar_tac))
        (fun q a d e => lambda_param_maybe_default_action st _ _ pos.val q 0 .Comma rfl a d e) hP hD)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (maybe_then_alt st toks src seeds .lambda_param_maybe_default 1 .Colon pos x _ (by scalar_tac) he hp
          (SeedsFit.lower hfit (by simp [rank]))
          (fun e he' => by
            rcases Nat.eq_or_lt_of_le he' with h | h
            · rw [← h]; exact SeedsFit.lower hfit (by simp [rank])
            · exact SeedsFit.later hfit (by scalar_tac))
          (fun q a d e => lambda_param_maybe_default_action st _ _ pos.val q 1 .Colon rfl a d e) hP hD)))
  rw [chain_run st _ _ .lambda_param_maybe_default pos.val [maybeAlt .Comma] (maybeAlt .Colon)
    (lambda_param_maybe_default_not_leftRec st) (lambda_param_maybe_default_body st) n]
  rfl

theorem parse_lambda_param_maybe_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .lambda_param lambda.parse_lambda_param c)
    (hD : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .default parameter.parse_default c) :
    SpecG st toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default b := by
  rw [parse_lambda_param_maybe_default_eq]
  exact desc_g_step st toks src .lambda_param_maybe_default maybeBody b
    (fun c hc => lambda_param_maybe_default_raw_step st toks src c (hP c hc) (hD c hc))

end seedbed_python.parser
