import Proofs.Parser.TstringDebug
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem build_interpolation_means (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (template : string.Template) (v : Spec.Node)
    (cv fv : Option Spec.Node) (hg : Good toks s) (hr : Room toks)
    (hp : template.open.val < toks.val.length) (hc : template.close.val < toks.val.length)
    (hpc : template.open.val ≤ template.close.val)
    (hv : Means (viewOf s) template.field.value v)
    (hconv : MeansO (viewOf s) template.field.conversion cv)
    (hfmt : MeansO (viewOf s) template.field.format fv)
    (hsc : ∀ c, cv = some c → Spanned c) (hsf : ∀ f, fv = some f → Spanned f) :
    string.build_interpolation source s template ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      s'.memo = s.memo ∧ ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id e,
        r = .Ok (some ⟨id, e⟩) ∧ e.val = template.close.val + 1 ∧ id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (Spec.interpolationNode (specSrc source) (specToks toks)
          (specSpan ⟨(toks.val[template.open.val]).range.start, (toks.val[template.close.val]).range.«end»⟩)
          v template.field.debug cv fv template.close.val) ∧
        InterpolationText (viewOf s') id template.field.debug (specSpan template.text)) ⦄ := by
  obtain ⟨field, text, pos, close⟩ := template
  simp only at hp hc hpc hv hconv hfmt ⊢
  unfold string.build_interpolation
  dsimp only
  step with conversion_code_eq h32 source s field cv fv hconv hfmt hsc as ⟨cc, hcc⟩
  step as ⟨e, he⟩
  step with add_node_range_exact toks s (.Expr (.Interpolation field.value ⟨text, tree.LiteralKind.Str⟩ cc
    field.format)) pos e hg hr (by scalar_tac) (by scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
  rcases h4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hp1, hc1, hv1⟩
  · step as ⟨cf, hcf⟩
    cases cf with
    | Continue x => simp [unbranch] at hcf
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 =>
        simp only [unbranch, core.result.Result.Err.injEq] at hcf
        subst hcf
        step*
        subst_vars
        exact ⟨h1, h2, h3, Or.inl ⟨rfl, hbig⟩⟩
  · step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e0 => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      have hsub : (viewOf s).Sub (viewOf s1) := by rw [hv1]; exact View.Sub.push _ _
      have hmf : Means (viewOf s1) id (Spec.Node.interpolation v
          (Spec.conversionCode (specSrc source) cv fv field.debug) fv
          (specSpan ⟨(toks.val[pos.val]).range.start, (toks.val[close.val]).range.«end»⟩)) := by
        have := ti_interpolation_means (viewOf s) id field.value ⟨text, tree.LiteralKind.Str⟩ cc field.format
          ⟨(toks.val[pos.val]).range.start, (toks.val[e.val - 1]).range.«end»⟩ v fv hid hv hfmt
        rw [← hv1] at this
        rw [spec_close_eq toks pos e close (by scalar_tac) hc hp] at this
        rw [hcc] at this
        exact this
      have htext : DirectInterpolationText (viewOf s1) id (specSpan text) := by
        rw [hv1]
        exact direct_interpolation_text_push _ _ _ _ _ _ _ hid
      by_cases hdb : field.debug = true
      · simp only [hdb, ↓reduceIte]
        rw [hdb] at hmf
        have := debug_pair_means h32 toks source s1 ⟨field, text, pos, close⟩ id v cv fv h1 hr hp hc hdb
          (hconv.grow hsub) (hfmt.grow hsub) hsc hsf hmf
        step with this as ⟨r1, s2, k1, k2, k3, k4⟩
        refine ⟨k1, h2.trans k2, by rw [k3, h3], ?_⟩
        rcases k4 with herr | ⟨jid, ej, hret, hend, hlt, hmeans, hchild⟩
        · exact Or.inl herr
        · exact Or.inr ⟨jid, ej, hret, hend, hlt, hmeans, id, hchild, htext.grow k2.2⟩
      · simp only [hdb, Bool.false_eq_true, ↓reduceIte]
        have hdb' : field.debug = false := by simpa using hdb
        step as ⟨r1, hr1⟩
        refine ⟨h1, h2, h3, Or.inr ⟨id, e, hr1, by scalar_tac, ?_, ?_, htext⟩⟩
        · have := hmf.lt
          simpa [viewOf, treeView] using this
        · simp only [Spec.interpolationNode, Bool.false_eq_true, ↓reduceIte]
          rw [hdb'] at hmf
          exact hmf

end seedbed_python.parser
