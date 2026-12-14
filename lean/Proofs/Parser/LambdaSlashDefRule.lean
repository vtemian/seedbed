import Proofs.Parser.LambdaSlashDefAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashDefBody : PairFnT SlashWithDefault := orElseG (slashDefThen .Comma) (slashDefThen .Colon)

theorem parse_lambda_slash_with_default_eq :
    lambda.parse_lambda_slash_with_default = viaDescendG slashDefBody := by
  funext src s pos x
  unfold lambda.parse_lambda_slash_with_default viaDescendG slashDefBody orElseG
  simp only [slash_with_default_then_eq]
  refine congrArg (fun k => Std.bind (descend s pos x) k) ?_
  funext r
  refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) ?_
  funext cf
  cases cf with
  | Break residual => rfl
  | Continue val =>
    refine congrArg (fun k => Std.bind (slashDefThen .Comma src s pos val) k) ?_
    funext p
    obtain ⟨r1, s1⟩ := p
    dsimp only [uncurry]
    refine congrArg (fun k => Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) k) ?_
    funext cf1
    cases cf1 with
    | Break residual => rfl
    | Continue val1 => cases val1 <;> rfl

theorem lambda_slash_with_default_body (st : Spec.Stubs) :
    (Spec.grammar st).body .lambda_slash_with_default =
      .choice ([slashDefAlt .Comma] ++ [slashDefAlt .Colon]) := rfl

theorem lambda_slash_with_default_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_slash_with_default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_slash_with_default_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (p q : Nat) (i : Nat) (follow : lambda.Follow) (hi : i = (match follow with | .Comma => 0 | .Colon => 1))
    (a b : List (Spec.PTree Spec.Value)) (e1 e2 : Nat) :
    (Spec.grammar st).action src toks .lambda_slash_with_default p q
      (.alt i (.seq [.list a, .list b, .tok e1, followTail follow e2])) =
        .slashDefaults (Spec.nodesOf a) (Spec.pairsOf b) := by
  subst hi
  cases follow <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.lambdaSlashWithDefaultAction, followTail]

theorem slash_def_fit (seeds : Seeds) (pos : Nat) (N : Spec.Rule)
    (hfit : SeedsFit .lambda_slash_with_default seeds pos) (hN : rank N < rank .lambda_slash_with_default) :
    ∀ e : Nat, pos ≤ e → SeedsFit N seeds e := by
  intro e he'
  rcases Nat.eq_or_lt_of_le he' with h | h
  · rw [← h]; exact SeedsFit.lower hfit hN
  · exact SeedsFit.later (SeedsFit.lower hfit hN) h

theorem lambda_slash_with_default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x)
    (hW : SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default x) :
    RawSpecG st toks src .lambda_slash_with_default slashDefBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold slashDefBody
  refine raw_of_altG st toks src seeds .lambda_slash_with_default _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (slashDefAlt .Comma))
      (slash_def_then_alt st toks src seeds 0 .Comma pos x _ (by scalar_tac) hr he hp
        (slash_def_fit seeds _ _ hfit (by simp [rank])) (slash_def_fit seeds _ _ hfit (by simp [rank]))
        (fun q a b e1 e2 => lambda_slash_with_default_action st _ _ pos.val q 0 .Comma rfl a b e1 e2) hN hW)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (slash_def_then_alt st toks src seeds 1 .Colon pos x _ (by scalar_tac) hr he hp
          (slash_def_fit seeds _ _ hfit (by simp [rank])) (slash_def_fit seeds _ _ hfit (by simp [rank]))
          (fun q a b e1 e2 => lambda_slash_with_default_action st _ _ pos.val q 1 .Colon rfl a b e1 e2)
          hN hW)))
  rw [chain_run st _ _ .lambda_slash_with_default pos.val [slashDefAlt .Comma] (slashDefAlt .Colon)
    (lambda_slash_with_default_not_leftRec st) (lambda_slash_with_default_body st) n]
  rfl

theorem parse_lambda_slash_with_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default c)
    (hW : ∀ c, c.val + 1 = b.val →
      SpecG st toks src .lambda_param_with_default lambda.parse_lambda_param_with_default c) :
    SpecG st toks src .lambda_slash_with_default lambda.parse_lambda_slash_with_default b := by
  rw [parse_lambda_slash_with_default_eq]
  exact desc_g_step st toks src .lambda_slash_with_default slashDefBody b
    (fun c hc => lambda_slash_with_default_raw_step st toks src hr c (hN c hc) (hW c hc))

end seedbed_python.parser
