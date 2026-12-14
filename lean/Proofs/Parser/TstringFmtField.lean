import Proofs.Parser.TstringFmtFieldAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tf_field_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs x)
    (hC : RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion x)
    (hF : RuleSpec st toks src .tstring_full_format_spec string.parse_tstring_full_format_spec x) :
    RawSpec st toks src .tstring_format_spec_replacement_field tfFieldBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .tstring_format_spec_replacement_field _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tf_field_alt hr.1 st toks src seeds pos x _ (by scalar_tac) hfit he hr hA hC hF))
  rw [chain_run st _ _ .tstring_format_spec_replacement_field pos.val [] tfFieldAlt (tf_field_not_leftRec st)
    (tf_field_body st) n]
  rfl

theorem parse_tstring_format_spec_replacement_field_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs c)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion c)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .tstring_full_format_spec string.parse_tstring_full_format_spec c) :
    RuleSpec st toks src .tstring_format_spec_replacement_field string.parse_tstring_format_spec_replacement_field b := by
  rw [parse_tstring_format_spec_replacement_field_eq]
  exact desc_rule_step st toks src .tstring_format_spec_replacement_field tfFieldBody b
    (fun c hc => tf_field_raw_step st toks src hr c (hA c hc) (hC c hc) (hF c hc))

end seedbed_python.parser
