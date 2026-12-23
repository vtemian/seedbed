import Proofs.Parser.TstringFieldClose
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ti_field_fmt_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos vend x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hfit : SeedsFit .tstring_replacement_field seeds pos.val)
    (hF : RuleSpec toks src .tstring_full_format_spec string.parse_tstring_full_format_spec x)
    (state2 : Parser) (hg : Good toks state2) (hml : state2.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf state2) state2.memo.val)
    (hms : MemoSolid toks state2.memo.val) (hp : pos.val < toks.val.length)
    (value : tree.NodeId) (vv : Spec.Node) (hmv : Means (viewOf state2) value vv)
    (debug : Bool) (eqT : Spec.PTree Spec.Value) (heq : Spec.isSome' eqT = debug)
    (hboundary : Spec.InterpolationBoundary (specSrc src) (specToks toks) pos.val vend.val debug)
    (conversion : Option tree.NodeId) (cv : Option Spec.Node) (hconv : MeansO (viewOf state2) conversion cv)
    (hsc : ∀ c, cv = some c → Spanned c) (convT : Spec.PTree Spec.Value) (hcT : Spec.optNode convT = cv)
    (after_bang : Usize) (hpa : pos.val < after_bang.val) (hab : after_bang.val < toks.val.length)
    (hle : vend.val ≤ after_bang.val) :
    tiFieldFmt src state2 x pos vend value debug conversion after_bang ⦃ r s' =>
      AltPost toks src seeds pos
        (fun n => SQ (specSrc src) (specToks toks) n [.opt (.ref .tstring_full_format_spec), .tok .Rbrace]
          [.tok pos.val, .val (.node vv), eqT, convT] after_bang.val) f
        (tiFieldQ src toks pos) state2 r s' ⦄ := by
  unfold tiFieldFmt
  step with hF seeds state2 after_bang he (SeedsFit.later hfit hpa) hg hab hml hm hms as ⟨r3, s3, h3⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h3
  have hAA := agree_of_agrees (agrees_fuel_le _ _ .tstring_full_format_spec _ _ hf _ g6)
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
  | Continue val3 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val3 with
    | none =>
      simp only []
      rw [show tiFieldClose src s3 pos vend value debug conversion after_bang none =
        tiFieldClose2 src s3 pos vend value debug conversion none after_bang by unfold tiFieldClose; simp only [bind_ok]; rfl]
      step with ti_field_close_spec h32 toks src seeds hr pos vend f s3 g1 g5 g7 hp value vv
        (hmv.grow g2.2) debug eqT heq hboundary conversion cv (hconv.grow g2.2) hsc convT hcT none none trivial
        (fun c h => nomatch h) (.opt none) rfl after_bang hpa hle as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_miss _ _ _ _ _ _ f hAA a6⟩
    | some hit =>
      simp only []
      obtain ⟨fn, hsa, hmf⟩ := g6
      have hev := ev_run hsa
      rw [show tiFieldClose src s3 pos vend value debug conversion after_bang (some hit) =
        tiFieldClose2 src s3 pos vend value debug conversion (some hit.value) hit.«end» by unfold tiFieldClose; simp only [bind_ok]; rfl]
      obtain ⟨g31, g32, g33⟩ := g3
      step with ti_field_close_spec h32 toks src seeds hr pos vend f s3 g1 g5 g7 hp value vv
        (hmv.grow g2.2) debug eqT heq hboundary conversion cv (hconv.grow g2.2) hsc convT hcT (some hit.value) (some fn)
        hmf (fun c h => by cases h; exact tfmt_spanned _ _ _ _ _ hsa) (.opt (some (.val (.node fn)))) rfl
        hit.«end» (by scalar_tac) (by scalar_tac) as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_hit _ _ _ _ _ _ _ _ f hev a6⟩

end seedbed_python.parser
