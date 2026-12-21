import Proofs.Parser.TstringFieldAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ti_field_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec toks src .annotated_rhs statement.parse_annotated_rhs x)
    (hC : RuleSpec toks src .fstring_conversion string.parse_fstring_conversion x)
    (hF : RuleSpec toks src .tstring_full_format_spec string.parse_tstring_full_format_spec x) :
    RawSpec toks src .tstring_replacement_field tiFieldBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt toks src seeds .tstring_replacement_field _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec toks src seeds pos x _ _ _ 0 _
      (AltSpec.mono (Q := tiFieldQ src toks pos) toks src seeds pos _ x _ _ (fun _ _ _ h => h.1)
        (ti_field_alt hr.1 toks src seeds pos x _ (by scalar_tac) hfit he hr hA hC hF)))
  rw [chain_run _ _ .tstring_replacement_field pos.val [] tiFieldAlt (ti_field_not_leftRec)
    (ti_field_body) n]
  rfl

theorem parse_tstring_replacement_field_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec toks src .annotated_rhs statement.parse_annotated_rhs c)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .fstring_conversion string.parse_fstring_conversion c)
    (hF : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .tstring_full_format_spec string.parse_tstring_full_format_spec c) :
    RuleSpec toks src .tstring_replacement_field string.parse_tstring_replacement_field b := by
  rw [parse_tstring_replacement_field_eq]
  exact desc_rule_step toks src .tstring_replacement_field tiFieldBody b
    (fun c hc => ti_field_raw_step toks src hr c (hA c hc) (hC c hc) (hF c hc))

end seedbed_python.parser
