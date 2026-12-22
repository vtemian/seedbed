import Proofs.Parser.TstringFieldFmt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ti_field_after_eq_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos vend x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hfit : SeedsFit .tstring_replacement_field seeds pos.val)
    (hC : RuleSpec toks src .fstring_conversion string.parse_fstring_conversion x)
    (hF : RuleSpec toks src .tstring_full_format_spec string.parse_tstring_full_format_spec x)
    (state1 : Parser) (hg : Good toks state1) (hml : state1.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf state1) state1.memo.val)
    (hms : MemoSolid toks state1.memo.val) (hp : pos.val < toks.val.length)
    (value : tree.NodeId) (vv : Spec.Node) (hmv : Means (viewOf state1) value vv)
    (debug : Bool) (eqT : Spec.PTree Spec.Value) (heq : Spec.isSome' eqT = debug)
    (hboundary : Spec.InterpolationBoundary (specSrc src) (specToks toks) pos.val vend.val debug)
    (after_equal : Usize) (hpa : pos.val < after_equal.val) (hab : after_equal.val < toks.val.length)
    (hle : vend.val ≤ after_equal.val) :
    tiFieldAfterEq src state1 x pos vend value debug after_equal ⦃ r s' =>
      AltPost toks src seeds pos
        (fun n => SQ (specSrc src) (specToks toks) n
          [.opt (.ref .fstring_conversion), .opt (.ref .tstring_full_format_spec), .tok .Rbrace]
          [.tok pos.val, .val (.node vv), eqT] after_equal.val) f
        (tiFieldQ src toks pos) state1 r s' ⦄ := by
  unfold tiFieldAfterEq
  step with hC seeds state1 after_equal he (SeedsFit.later hfit hpa) hg hab hml hm hms as ⟨r2, s2, h2⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h2
  have hAA := agree_of_agrees (agrees_fuel_le _ _ .fstring_conversion _ _ hf _ g6)
    (Q := fun _ _ => True) (fun _ _ _ => trivial)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, trivial, agree_optref_err _ _ _ _ _ _ _ hAA⟩
  | Continue val2 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val2 with
    | none =>
      simp only []
      rw [show tiFieldAfterConv src s2 x pos vend value debug after_equal none =
        tiFieldFmt src s2 x pos vend value debug none after_equal by unfold tiFieldAfterConv; simp only [bind_ok]; rfl]
      step with ti_field_fmt_spec h32 toks src seeds hr pos vend x f hf he hfit hF s2 g1
        (by rw [g2.1]; exact hml) g5 g7 hp value vv (hmv.grow g2.2) debug eqT heq hboundary none none trivial
        (fun c h => nomatch h) (.opt none) rfl after_equal hpa hab hle as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_miss _ _ _ _ _ _ f hAA a6⟩
    | some hit =>
      simp only []
      rcases hit with ⟨hv, hend⟩
      obtain ⟨cn, hsa, hmc⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      have hlt : hend.val < toks.val.length := lt_of_solid he (node := hv) (q := hend) g4 g32
      rw [show tiFieldAfterConv src s2 x pos vend value debug after_equal (some ⟨hv, hend⟩) =
        tiFieldFmt src s2 x pos vend value debug (some hv) hend by unfold tiFieldAfterConv; simp only [bind_ok]; rfl]
      step with ti_field_fmt_spec h32 toks src seeds hr pos vend x f hf he hfit hF s2 g1
        (by rw [g2.1]; exact hml) g5 g7 hp value vv (hmv.grow g2.2) debug eqT heq hboundary (some hv) (some cn) hmc
        (fun c h => by cases h; exact conv_spanned _ _ _ _ _ hsa) (.opt (some (.val (.node cn)))) rfl hend
        (by scalar_tac) hlt (by scalar_tac) as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_hit _ _ _ _ _ _ _ _ f hev a6⟩

end seedbed_python.parser
