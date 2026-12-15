import Proofs.Parser.ParamParametersRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem dp_parse_params_eq :
    parameter.parse_params = viaDescend parameter.parse_parameters := by
  funext src s pos x
  unfold parameter.parse_params viaDescend
  rfl

theorem dp_params_body (st : Spec.Stubs) :
    (Spec.grammar st).body .params = .choice ([] ++ [passAlt .parameters]) := rfl

theorem dp_params_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .params = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem dp_params_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .params p q (.alt 0 (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.lambdaParamsAction]

theorem dp_params_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hP : RuleSpec st toks src .parameters parameter.parse_parameters x) :
    RawSpec st toks src .params parameter.parse_parameters x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .params _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (pass_alt st toks src seeds
      .params .parameters 0 _ pos x _
      (fun q v => dp_params_actions st _ pos.val q v)
      (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hP))
  rw [chain_run st _ _ .params pos.val [] (passAlt .parameters)
    (dp_params_not_leftRec st) (dp_params_body st) n]
  rfl

theorem parse_params_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .parameters parameter.parse_parameters c) :
    RuleSpec st toks src .params parameter.parse_params b := by
  rw [dp_parse_params_eq]
  exact desc_rule_step st toks src .params parameter.parse_parameters b
    (fun c hc => dp_params_raw_step st toks src c (hP c hc))

end seedbed_python.parser
