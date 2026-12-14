import Proofs.Parser.FstringFieldAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem field_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs x)
    (hC : RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion x)
    (hF : RuleSpec st toks src .fstring_full_format_spec string.parse_fstring_full_format_spec x) :
    RawSpec st toks src .fstring_replacement_field fieldBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .fstring_replacement_field _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (field_alt hr.1 st toks src seeds pos x _ (by scalar_tac) hfit he hr hA hC hF))
  rw [chain_run st _ _ .fstring_replacement_field pos.val [] fieldAlt (field_not_leftRec st)
    (field_body st) n]
  rfl

theorem parse_fstring_replacement_field_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs c)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion c)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .fstring_full_format_spec string.parse_fstring_full_format_spec c) :
    RuleSpec st toks src .fstring_replacement_field string.parse_fstring_replacement_field b := by
  rw [parse_fstring_replacement_field_eq]
  exact desc_rule_step st toks src .fstring_replacement_field fieldBody b
    (fun c hc => field_raw_step st toks src hr c (hA c hc) (hC c hc) (hF c hc))

end seedbed_python.parser
