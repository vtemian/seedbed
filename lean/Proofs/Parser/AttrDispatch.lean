import Proofs.Parser.AttrTail
import Proofs.Parser.RefThenSeeded
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem refThen_zero_noa (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    refThen pattern.parse_name_or_attr attrTail src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold refThen
  have h0 : pattern.parse_name_or_attr src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
    rw [parse_name_or_attr_eq]
    exact viaDescend_zero nameOrAttrBody src s pos x hx
  step with h0 as ⟨r, s1, h1, o, h2⟩
  subst h1 h2
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue y => simp [unbranch] at hcf
  | Break e =>
    cases e with
    | Ok y => exact nomatch y
    | Err e =>
      simp [unbranch] at hcf
      subst hcf
      step*
      simp_all [resErr]

theorem attr_dispatch (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (he : EndsEof toks)
    (hfit : SeedsFit (specRule .Attr) seeds pos.val) (hp : pos.val < toks.val.length)
    (hN : SeededSpec st toks src .Attr .name_or_attr pattern.parse_name_or_attr x) (hr : Room toks) :
    DispatchSpecG st toks src seeds .Attr pos x := by
  intro s b hz hlt hg hml hm hms
  rw [attr_dispatch_eq, attr_raw_eq]
  by_cases hx : x.val = 0
  · obtain rfl := hz hx
    refine WP.spec_mono (refThen_zero_noa src s pos x hx) ?_
    rintro ⟨r, s1⟩ ⟨h1, o, h2⟩
    subst h1 h2
    refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, fun _ => ⟨o, rfl⟩⟩
    have hxz : x.val / 2 = 0 := by rw [hx]
    show roundOf st (specSrc src) (specToks toks) (specRule .Attr) pos.val (x.val / 2) .fail = none
    rw [hxz, round_chain_gen st (specSrc src) (specToks toks) (specRule .Attr) pos.val .fail []
      (.seq [.ref .name_or_attr, .tok .Dot, .tok .Name]) (attr_body st) 0]
    simp only [List.map_nil, chainTo, Option.map_eq_none_iff]
    have h0 : bx st (specSrc src) (specToks toks) (specRule .Attr) pos.val .fail 0
        (.seq [.ref .name_or_attr, .tok .Dot, .tok .Name]) = none :=
      (bx_ref_seeded st (specSrc src) (specToks toks) (specRule .Attr) .name_or_attr pos.val .fail
        (by decide) [.Dot, .Name] 0).trans rfl
    rw [h0]
    rfl
  · have hx' : 0 < x.val := by scalar_tac
    have A0 := ref_then_seeded_spec st toks src seeds b .Attr .name_or_attr pattern.parse_name_or_attr pos x
      [.Dot, .Name] attrTail (x.val / 2)
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .attr pos.val nodes (.alt 0 t) hit)
      he hp (Nat.le_refl _) hlt hfit (by decide) hN
      (attr_tail_gen_spec st toks src _ pos x (x.val / 2) hr .attr
        (fun p q k i a => action_attr_rule st (specSrc src) (specToks toks) p q k i a))
    have C := last_spec st toks src (addSeed seeds .Attr pos.val b) pos x
      (refThen pattern.parse_name_or_attr attrTail) _ (x.val / 2) 0
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .attr pos.val nodes t hit) A0
    refine WP.spec_mono (C s hg hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, round_of_agree (fun n => round_chain_gen st _ _ _ _ b []
      (.seq [.ref .name_or_attr, .tok .Dot, .tok .Name]) (attr_body st) n) a6,
      fun h => absurd h hx⟩

theorem parse_attr_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → SeededSpec st toks src .Attr .name_or_attr pattern.parse_name_or_attr c) :
    RuleSpec st toks src .attr pattern.parse_attr b := by
  rw [parse_attr_eq]
  exact lr_stepG .Attr st toks src b (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    (fun seeds pos x he hfit hp hx => attr_dispatch st toks src seeds pos x he hfit hp (hN x hx) hr)

end seedbed_python.parser
