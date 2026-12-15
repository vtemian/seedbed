import Proofs.Parser.TypeParamSpec
import Proofs.Parser.TypeParamList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def typeParamBody : RuleFn :=
  orElse type_param.type_var (orElse type_param.type_var_tuple type_param.param_spec)

theorem parse_type_param_eq : type_param.parse_type_param = viaDescend typeParamBody := by
  funext src s pos x
  unfold type_param.parse_type_param viaDescend typeParamBody orElse
  rfl

theorem type_param_body (st : Spec.Stubs) : (Spec.grammar st).body .type_param =
    .choice ([tpAlt0, tpAlt1] ++ [tpAlt2]) := rfl

theorem type_param_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .type_param = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem type_param_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hB : RuleSpec st toks src .type_param_bound type_param.parse_type_param_bound x)
    (hD : RuleSpec st toks src .type_param_default type_param.parse_type_param_default x)
    (hS : RuleSpec st toks src .type_param_starred_default
      type_param.parse_type_param_starred_default x) :
    RawSpec st toks src .type_param typeParamBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold typeParamBody
  rw [type_var_eq, type_var_tuple_eq, param_spec_eq]
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have c2 := last_spec st toks src seeds pos x _ _ ((x.val + 1) / 2 - 1) 2
    (ActQ st (specSrc src) (specToks toks) .type_param pos.val)
    (param_spec_alt st toks src seeds pos x _ hf hfit he hr hD)
  have c1 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .type_param pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (type_var_tuple_alt st toks src seeds pos x _ hf hfit he hr hS) c2
  have c0 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .type_param pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (type_var_alt st toks src seeds pos x _ hf hfit he hr hB hD) c1
  refine raw_of_alt st toks src seeds .type_param _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .type_param pos.val [tpAlt0, tpAlt1] tpAlt2
    (type_param_not_leftRec st) (type_param_body st) n]
  rfl

theorem parse_type_param_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hB : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .type_param_bound type_param.parse_type_param_bound c)
    (hD : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .type_param_default type_param.parse_type_param_default c)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .type_param_starred_default
        type_param.parse_type_param_starred_default c) :
    RuleSpec st toks src .type_param type_param.parse_type_param b := by
  rw [parse_type_param_eq]
  exact desc_rule_step st toks src .type_param typeParamBody b
    (fun c hc => type_param_raw_step st toks src hr c (hB c hc) (hD c hc) (hS c hc))

end seedbed_python.parser
