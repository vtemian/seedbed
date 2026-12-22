import Proofs.Parser.TstringFieldBody
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def FieldText (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Usize)
    (nodes : View) (hit : Hit tree.NodeId) : Prop :=
  ∃ delimiter debug,
    Spec.InterpolationBoundary (specSrc src) (specToks toks) pos.val delimiter debug ∧
    delimiter < hit.«end».val ∧
    InterpolationText nodes hit.value debug (Spec.interpolationText (specToks toks) pos.val delimiter)

def tiFieldQ (src : Slice U8) (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop :=
  fun nodes t hit =>
    ActQ (specSrc src) (specToks toks) .tstring_replacement_field pos.val nodes (.alt 0 t) hit ∧
    FieldText src toks pos nodes hit

theorem ti_field_close_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos vend : Usize) (f : Nat) (state3 : Parser)
    (hg : Good toks state3)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf state3) state3.memo.val)
    (hms : MemoSolid toks state3.memo.val) (hp : pos.val < toks.val.length)
    (value : tree.NodeId) (vv : Spec.Node) (hmv : Means (viewOf state3) value vv)
    (debug : Bool) (eqT : Spec.PTree Spec.Value) (heq : Spec.isSome' eqT = debug)
    (hboundary : Spec.InterpolationBoundary (specSrc src) (specToks toks) pos.val vend.val debug)
    (conversion : Option tree.NodeId) (cv : Option Spec.Node) (hconv : MeansO (viewOf state3) conversion cv)
    (hsc : ∀ c, cv = some c → Spanned c) (convT : Spec.PTree Spec.Value) (hcT : Spec.optNode convT = cv)
    (format : Option tree.NodeId) (fv : Option Spec.Node) (hfmt : MeansO (viewOf state3) format fv)
    (hsf : ∀ c, fv = some c → Spanned c) (fmtT : Spec.PTree Spec.Value) (hfT : Spec.optNode fmtT = fv)
    (close : Usize) (hpc : pos.val < close.val) (hle : vend.val ≤ close.val) :
    tiFieldClose2 src state3 pos vend value debug conversion format close ⦃ r s' =>
      AltPost toks src seeds pos
        (fun n => SQ (specSrc src) (specToks toks) n [.tok .Rbrace]
          [.tok pos.val, .val (.node vv), eqT, convT, fmtT] close.val) f
        (tiFieldQ src toks pos) state3 r s' ⦄ := by
  have ht := hg.1
  unfold tiFieldClose2
  step with at_kind_spec state3 close .Rbrace kind_rbrace as ⟨b1, hb1⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hb1.mp hb
    have hk' := kindAt_of_at toks state3 close.val .Rbrace ht hlt hk
    have hc : close.val < toks.val.length := by rw [← ht]; exact hlt
    have hd : vend.val < toks.val.length := by simpa [specToks] using hboundary.inBounds
    step with interpolation_text_spec toks state3 pos vend hg hp hd as ⟨text, hspan⟩
    step with build_interpolation_means h32 toks src state3 ⟨⟨value, debug, conversion, format⟩, text, pos, close⟩
      vv cv fv hg hr hp hc (Nat.le_of_lt hpc) hmv hconv hfmt hsc hsf as ⟨r, s1, h1, h2, h3, h4⟩
    rcases h4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmean, htext⟩
    · exact ⟨h1, h2, trivial, trivial, trivial, hbig⟩
    · have hlay : Spec.isLayoutKind (toks.val[e.val - 1]'(by scalar_tac)).kind = false := by
        have hee : e.val - 1 = close.val := by scalar_tac
        have hkk : (toks.val[close.val]).kind = .Rbrace := by simpa [ht] using hk
        simp only [hee, hkk, Spec.isLayoutKind]
      have hsolid : 0 < e.val ∧ ∃ h : e.val - 1 < toks.val.length,
          Spec.isLayoutKind (toks.val[e.val - 1]).kind = false := ⟨by scalar_tac, by scalar_tac, hlay⟩
      refine ⟨h1, h2, ⟨by scalar_tac, by scalar_tac, hid⟩, hsolid,
        ⟨by rw [h3]; exact MemoCorrect.grow hm h2.2, by rw [h3]; exact hms⟩,
        .seq ([.tok pos.val, .val (.node vv), eqT, convT, fmtT] ++ [.tok close.val]),
        eventually_const (fun n => ?_), ?_⟩
      · simp only [SQ_tok, hk', ↓reduceIte, he]
        rfl
      · refine ⟨?_, vend.val, debug, hboundary, ?_, ?_⟩
        · refine ⟨Spec.interpolationNode (specSrc src) (specToks toks) (Spec.extra (specToks toks) pos.val e.val) vv
            debug cv fv close.val, ?_, ?_⟩
          · show Spec.pythonGrammar.action (specSrc src) (specToks toks) .tstring_replacement_field pos.val
              e.val (.alt 0 (.seq [.tok pos.val, .val (.node vv), eqT, convT, fmtT, .tok close.val])) =
              .node (Spec.interpolationNode (specSrc src) (specToks toks) (Spec.extra (specToks toks) pos.val e.val) vv
                debug cv fv close.val)
            rw [ti_field_actions, heq, hcT, hfT]
          · rw [extra_range toks pos.val e.val hp (by scalar_tac) (by scalar_tac) hlay]
            have := spec_close_eq toks pos e close he hc hp
            rw [this]
            exact hmean
        · show vend.val < e.val
          scalar_tac
        · change InterpolationText (viewOf s1) id debug (specSpan text) at htext
          rw [hspan] at htext
          exact htext
  · rename_i hb
    have hk' := kindAt_of_not_at toks state3 close.val .Rbrace ht (fun h => hb (hb1.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hk', ↓reduceIte])⟩

end seedbed_python.parser
