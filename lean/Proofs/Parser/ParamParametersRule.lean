import Proofs.Parser.ParamParamsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dp_paramsBody : RuleFn :=
  orElse parameter.slash_no_default_parameters (orElse parameter.slash_with_default_parameters
    (orElse parameter.plain_parameters (orElse parameter.defaulted_parameters parameter.star_parameters)))

theorem dp_parse_parameters_eq : parameter.parse_parameters = viaDescend dp_paramsBody := by
  funext src s pos x
  unfold parameter.parse_parameters viaDescend dp_paramsBody orElse
  rfl

theorem dp_parameters_body : Spec.pythonGrammar.body .parameters =
    .choice ([dp_paramsAlt0, dp_paramsAlt1, dp_paramsAlt2, dp_paramsAlt3] ++ [dp_paramsAlt4]) := rfl

theorem dp_parameters_not_leftRec :
    Spec.pythonGrammar.leftRec .parameters = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem dp_parameters_raw_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS0 : ListSpec toks src .slash_no_default parameter.parse_slash_no_default x)
    (hN : RuleSpec toks src .param_no_default parameter.parse_param_no_default x)
    (hW : SpecG toks src .param_with_default parameter.parse_param_with_default x)
    (hSD : SpecG toks src .slash_with_default parameter.parse_slash_with_default x)
    (hS : SpecG toks src .star_etc parameter.parse_star_etc x) :
    RawSpec toks src .parameters dp_paramsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold dp_paramsBody
  refine raw_of_alt toks src seeds .parameters _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x parameter.slash_no_default_parameters _ _ _
      ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val dp_paramsAlt0)
      (dp_params_alt0 toks src seeds hr pos x _ (by scalar_tac) he hp hfit hS0 hN hW hS)
      (orElse_spec toks src seeds pos x parameter.slash_with_default_parameters _ _ _
        ((x.val + 1) / 2 - 1) 1 _
        (cx_mono (specSrc src) (specToks toks) pos.val dp_paramsAlt1)
        (dp_params_alt1 toks src seeds hr pos x _ (by scalar_tac) he hp hfit hSD hW hS)
        (orElse_spec toks src seeds pos x parameter.plain_parameters _ _ _
          ((x.val + 1) / 2 - 1) 2 _
          (cx_mono (specSrc src) (specToks toks) pos.val dp_paramsAlt2)
          (dp_params_alt2 toks src seeds hr pos x _ (by scalar_tac) he hp hfit hN hW hS)
          (orElse_spec toks src seeds pos x parameter.defaulted_parameters _ _ _
            ((x.val + 1) / 2 - 1) 3 _
            (cx_mono (specSrc src) (specToks toks) pos.val dp_paramsAlt3)
            (dp_params_alt3 toks src seeds hr pos x _ (by scalar_tac) he hp hfit hW hS)
            (last_spec toks src seeds pos x _ _ _ 4 _
              (dp_params_alt4 toks src seeds hr pos x _ (by scalar_tac) he hp hfit hS))))))
  rw [chain_run _ _ .parameters pos.val [dp_paramsAlt0, dp_paramsAlt1, dp_paramsAlt2, dp_paramsAlt3]
    dp_paramsAlt4 (dp_parameters_not_leftRec) (dp_parameters_body) n]
  rfl

theorem parse_parameters_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS0 : ∀ c, c.val + 1 = b.val →
      ListSpec toks src .slash_no_default parameter.parse_slash_no_default c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .param_no_default parameter.parse_param_no_default c)
    (hW : ∀ c, c.val + 1 = b.val →
      SpecG toks src .param_with_default parameter.parse_param_with_default c)
    (hSD : ∀ c, c.val + 1 = b.val →
      SpecG toks src .slash_with_default parameter.parse_slash_with_default c)
    (hS : ∀ c, c.val + 1 = b.val →
      SpecG toks src .star_etc parameter.parse_star_etc c) :
    RuleSpec toks src .parameters parameter.parse_parameters b := by
  rw [dp_parse_parameters_eq]
  exact desc_rule_step toks src .parameters dp_paramsBody b
    (fun c hc => dp_parameters_raw_step toks src hr c (hS0 c hc) (hN c hc) (hW c hc) (hSD c hc)
      (hS c hc))

end seedbed_python.parser
