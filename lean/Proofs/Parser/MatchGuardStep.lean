import Proofs.Parser.Repeat
import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def guardBody : RuleFn := tokThen .KwIf expression.parse_named_expression

theorem parse_guard_eq : pattern.parse_guard = viaDescend guardBody := by
  funext src s pos x
  unfold pattern.parse_guard viaDescend guardBody tokThen
  rfl

theorem guard_body (st : Spec.Stubs) : (Spec.grammar st).body .guard =
    .choice ([] ++ [preAlt .KwIf .named_expression]) := rfl

theorem guard_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .guard = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kw_if_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.KwIf.read_discriminant ↔ k' = .KwIf := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem guard_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    RawSpec st toks src .guard guardBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold guardBody
  refine raw_of_alt st toks src seeds .guard _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (AltSpec.mono (Q := SepQ pos.val)
        (Q' := fun nodes t hit => ActQ st (specSrc src) (specToks toks) .guard pos.val nodes (.alt 0 t) hit)
        st toks src seeds pos _ x _ _
        (fun nodes t hit ⟨v, htv, hmv⟩ => ⟨v, by
          rw [htv]; simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
            Spec.guardAction], hmv⟩)
        (tok_then_alt st toks src seeds .KwIf .named_expression _ pos x _ kw_if_kind (by simp) he
          (by scalar_tac) (SeedsFit.later hfit (by scalar_tac)) hN)))
  rw [chain_run st _ _ .guard pos.val [] (preAlt .KwIf .named_expression) (guard_not_leftRec st)
    (guard_body st) n]
  rfl

theorem parse_guard_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c) :
    RuleSpec st toks src .guard pattern.parse_guard b := by
  rw [parse_guard_eq]
  exact desc_rule_step st toks src .guard guardBody b (fun c hc => guard_raw_step st toks src c (hN c hc))

end seedbed_python.parser
