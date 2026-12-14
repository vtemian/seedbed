import Proofs.Parser.Lookahead
import Proofs.Parser.Repeat
import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tok_pass_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (k : token.TokenKind) (pos y : Usize) (f : Nat)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hne : k ≠ .EndOfFile)
    (hact : ∀ q e v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok e, .val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds (pos.val + 1)) (he : EndsEof toks) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (tokThen k fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt k N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) :=
  AltSpec.mono st toks src seeds pos _ y _ f
    (fun nodes t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact hact _ _ v, hmv⟩)
    (tok_then_alt st toks src seeds k N fN pos y f hk hne he hf hfit hT)

def defaultBody : RuleFn := tokThen .Equal expression.parse_expression

theorem parse_default_eq : parameter.parse_default = viaDescend defaultBody := by
  funext src s pos x
  unfold parameter.parse_default viaDescend defaultBody tokThen
  rfl

theorem default_body (st : Spec.Stubs) : (Spec.grammar st).body .default =
    .choice ([] ++ [preAlt .Equal .expression]) := rfl

theorem default_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .default = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem default_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpec st toks src .default defaultBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold defaultBody
  refine raw_of_alt st toks src seeds .default _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .default .expression 0 _ .Equal pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.defaultAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hE))
  rw [chain_run st _ _ .default pos.val [] (preAlt .Equal .expression) (default_not_leftRec st)
    (default_body st) n]
  rfl

theorem parse_default_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .default parameter.parse_default b := by
  rw [parse_default_eq]
  exact desc_rule_step st toks src .default defaultBody b (fun c hc => default_raw_step st toks src c (hE c hc))

def kwdsBody : RuleFn := tokThen .DoubleStar lambda.parse_lambda_param_no_default

theorem parse_lambda_kwds_eq : lambda.parse_lambda_kwds = viaDescend kwdsBody := by
  funext src s pos x
  unfold lambda.parse_lambda_kwds viaDescend kwdsBody tokThen
  rfl

theorem lambda_kwds_body (st : Spec.Stubs) : (Spec.grammar st).body .lambda_kwds =
    .choice ([] ++ [preAlt .DoubleStar .lambda_param_no_default]) := rfl

theorem lambda_kwds_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_kwds = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_kwds_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hN : RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default x) :
    RawSpec st toks src .lambda_kwds kwdsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold kwdsBody
  refine raw_of_alt st toks src seeds .lambda_kwds _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tok_pass_alt st toks src seeds .lambda_kwds .lambda_param_no_default 0 _ .DoubleStar pos x _
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q e v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.lambdaKwdsAction])
        (SeedsFit.later hfit (by scalar_tac)) he (by scalar_tac) hN))
  rw [chain_run st _ _ .lambda_kwds pos.val [] (preAlt .DoubleStar .lambda_param_no_default)
    (lambda_kwds_not_leftRec st) (lambda_kwds_body st) n]
  rfl

theorem parse_lambda_kwds_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .lambda_param_no_default lambda.parse_lambda_param_no_default c) :
    RuleSpec st toks src .lambda_kwds lambda.parse_lambda_kwds b := by
  rw [parse_lambda_kwds_eq]
  exact desc_rule_step st toks src .lambda_kwds kwdsBody b
    (fun c hc => lambda_kwds_raw_step st toks src c (hN c hc))

end seedbed_python.parser
