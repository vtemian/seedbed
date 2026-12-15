import Proofs.Parser.AttrDispatch
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem name_or_attr_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hA : RuleSpec st toks src .attr pattern.parse_attr x) :
    RawSpec st toks src .name_or_attr nameOrAttrBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold nameOrAttrBody
  have hf : (x.val + 1) / 2 - 1 ≤ x.val / 2 := by scalar_tac
  have c1 := tok_else_spec st toks src seeds pos x .Name kind_name (by simp [Spec.isLayoutKind])
    (nameCtxProd .Load) (fun sp => .name .Load sp) noMatchFn (fun _ => some .fail)
    ((x.val + 1) / 2 - 1) 1
    (ActQ st (specSrc src) (specToks toks) .name_or_attr pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      rw [he', action_noa_name st (specSrc src) (specToks toks) pos.val (pos.val + 1) pos.val,
        tokSpan_spec toks pos.val hp], hm'⟩)
    (name_ctx_prod .Load toks) (noMatch_alt st toks src seeds pos x _ _)
  have c0 := orElse_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0
    (ActQ st (specSrc src) (specToks toks) .name_or_attr pos.val)
    (cx_mono st (specSrc src) (specToks toks) pos.val _)
    (pass_alt st toks src seeds .name_or_attr .attr 0 _ pos x _
      (fun q v => action_noa_pass st (specSrc src) (specToks toks) pos.val q (.node v))
      (SeedsFit.lower hfit (by decide)) he hp hf hA) c1
  refine raw_of_alt st toks src seeds .name_or_attr _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .name_or_attr pos.val [.seq [.ref .attr]] (.seq [.tok .Name])
    (noa_leftRec st) (noa_body st) n]
  rfl

theorem parse_name_or_attr_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .attr pattern.parse_attr c) :
    RuleSpec st toks src .name_or_attr pattern.parse_name_or_attr b := by
  rw [parse_name_or_attr_eq]
  exact desc_rule_step st toks src .name_or_attr nameOrAttrBody b
    (fun c hc => name_or_attr_raw_step st toks src hr c (hA c hc))

end seedbed_python.parser
