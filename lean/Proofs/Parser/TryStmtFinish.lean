import Proofs.Parser.TryStmtBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem finish_try_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (parts : compound.TryParts) (tail : compound.TryTail) (pos : Usize)
    (bs hs os fs : List Spec.Node) (hg : Good toks s1)
    (he : tail.«end».val ≤ toks.val.length)
    (hbm : MeansAll (viewOf s1) parts.body.val bs) (hhm : MeansAll (viewOf s1) parts.handlers.val hs)
    (hom : MeansAll (viewOf s1) tail.orelse.val os) (hfm : MeansAll (viewOf s1) tail.finalbody.val fs) :
    compound.finish_try s1 pos parts tail ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧
      s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, tail.«end»⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (tryNode parts.star bs hs os fs
          (Spec.extra (specToks toks) pos.val tail.«end».val))) ⦄ := by
  unfold compound.finish_try
  step with add_list_content toks s1 (alloc.vec.Vec.deref parts.body) hg hr as ⟨r, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain ⟨he', hbig⟩ := g4 e' rfl
      subst he'
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val rfl
    step with add_list_content toks s2 (alloc.vec.Vec.deref parts.handlers) g1 hr as ⟨r1, s3, h1, h2, h3, h4, h5⟩
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain ⟨he', hbig⟩ := h4 e' rfl
        subst he'
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, by rw [h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      simp only []
      obtain ⟨e3, st3, ln3⟩ := h5 val1 rfl
      step with add_list_content toks s3 (alloc.vec.Vec.deref tail.orelse) h1 hr as ⟨r2, s4, i1, i2, i3, i4, i5⟩
      step as ⟨cf2, hcf2⟩
      cases cf2 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e' =>
          simp only [unbranch] at hcf2
          subst hcf2
          step*
          obtain ⟨he', hbig⟩ := i4 e' rfl
          subst he'
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨i1, g2.trans (h2.trans i2), by rw [i3, h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        simp only []
        obtain ⟨e4, st4, ln4⟩ := i5 val2 rfl
        step with add_list_content toks s4 (alloc.vec.Vec.deref tail.finalbody) i1 hr as
          ⟨r3, s5, j1, j2, j3, j4, j5⟩
        step as ⟨cf3, hcf3⟩
        cases cf3 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e' =>
            simp only [unbranch] at hcf3
            subst hcf3
            step*
            obtain ⟨he', hbig⟩ := j4 e' rfl
            subst he'
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            exact ⟨j1, g2.trans (h2.trans (i2.trans j2)), by rw [j3, i3, h3, g3],
              Or.inl ⟨by simp [resErr], hbig⟩⟩
        | Continue val3 =>
          simp only [unbranch] at hcf3
          subst hcf3
          simp only []
          obtain ⟨e5, st5, ln5⟩ := j5 val3 rfl
          have hgrow : Grow s1 s5 := g2.trans (h2.trans (i2.trans j2))
          generalize parts.star = star at *
          cases star <;>
          · simp only [↓reduceIte, Bool.false_eq_true, bind_ok]
            step with finish_solid_range toks s5 _ pos tail.«end» j1 hr as ⟨r4, s6, f1, f2, f3, f4⟩
            have hsub15 : (viewOf s1).Sub (viewOf s5) := hgrow.2
            rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha, hc, hv⟩
            · exact ⟨f1, hgrow.trans f2, by rw [f3, j3, i3, h3, g3], Or.inl ⟨rfl, hbig⟩⟩
            · refine ⟨f1, hgrow.trans f2, by rw [f3, j3, i3, h3, g3], Or.inr ⟨id, rfl, ?_, ?_⟩⟩
              · have := congrArg (fun v : View => v.nodes.length) hv
                simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
                show id.val < s6.arena.nodes.val.length
                rw [hid]
                scalar_tac
              · obtain ⟨K1, hK1⟩ := hbm
                obtain ⟨K2, hK2⟩ := hhm
                obtain ⟨K3, hK3⟩ := hom
                obtain ⟨K4, hK4⟩ := hfm
                obtain ⟨K, hl1, hl2, hl3, hl4⟩ : ∃ K, K1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K ∧ K4 ≤ K :=
                  ⟨max K1 (max K2 (max K3 K4)), by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
                have m1 := listMapM_le (fun a => meaning_le_gen hsub15 K1 K hl1 a) _ _ (hK1 K1 (Nat.le_refl _))
                have m2 := listMapM_le (fun a => meaning_le_gen hsub15 K2 K hl2 a) _ _ (hK2 K2 (Nat.le_refl _))
                have m3 := listMapM_le (fun a => meaning_le_gen hsub15 K3 K hl3 a) _ _ (hK3 K3 (Nat.le_refl _))
                have m4 := listMapM_le (fun a => meaning_le_gen hsub15 K4 K hl4 a) _ _ (hK4 K4 (Nat.le_refl _))
                have el2 : (viewOf s2).lists = (viewOf s1).lists ++ parts.body.val := by
                  rw [e2]; simp [alloc.vec.Vec.deref]
                have el3 : (viewOf s3).lists = (viewOf s2).lists ++ parts.handlers.val := by
                  rw [e3]; simp [alloc.vec.Vec.deref]
                have el4 : (viewOf s4).lists = (viewOf s3).lists ++ tail.orelse.val := by
                  rw [e4]; simp [alloc.vec.Vec.deref]
                have el5 : (viewOf s5).lists = (viewOf s4).lists ++ tail.finalbody.val := by
                  rw [e5]; simp [alloc.vec.Vec.deref]
                have d1 : (alloc.vec.Vec.deref parts.body).val.length = parts.body.val.length := by
                  simp [alloc.vec.Vec.deref]
                have d2 : (alloc.vec.Vec.deref parts.handlers).val.length = parts.handlers.val.length := by
                  simp [alloc.vec.Vec.deref]
                have d3 : (alloc.vec.Vec.deref tail.orelse).val.length = tail.orelse.val.length := by
                  simp [alloc.vec.Vec.deref]
                have d4 : (alloc.vec.Vec.deref tail.finalbody).val.length = tail.finalbody.val.length := by
                  simp [alloc.vec.Vec.deref]
                have p1 : (viewOf s2).lists <+: (viewOf s5).lists := by
                  rw [el5, el4, el3]
                  exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
                have p2 : (viewOf s3).lists <+: (viewOf s5).lists := by
                  rw [el5, el4]
                  exact (List.prefix_append _ _).trans (List.prefix_append _ _)
                have p3 : (viewOf s4).lists <+: (viewOf s5).lists := by
                  rw [el5]
                  exact List.prefix_append _ _
                have sb : slice (viewOf s5).lists val.start.val val.len.val = some parts.body.val := by
                  rw [st2, ln2, d1]
                  exact slice_le (by rw [← el2]; exact p1) _ _ _
                    (slice_append (viewOf s1).lists parts.body.val)
                have sh : slice (viewOf s5).lists val1.start.val val1.len.val = some parts.handlers.val := by
                  rw [st3, ln3, d2]
                  exact slice_le (by rw [← el3]; exact p2) _ _ _
                    (slice_append (viewOf s2).lists parts.handlers.val)
                have so : slice (viewOf s5).lists val2.start.val val2.len.val = some tail.orelse.val := by
                  rw [st4, ln4, d3]
                  exact slice_le (by rw [← el4]; exact p3) _ _ _
                    (slice_append (viewOf s3).lists tail.orelse.val)
                have sf : slice (viewOf s5).lists val3.start.val val3.len.val = some tail.finalbody.val := by
                  rw [st5, ln5, d4, el5]
                  exact slice_append _ _
                have hnode : id.val = (viewOf s5).nodes.length := by simpa [viewOf, treeView] using hid
                rw [hv]
                have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) pos.val tail.«end».val := by
                  rw [extra_eq_solidStop toks pos.val tail.«end».val he]
                  have ht3 : s5.tokens.val = toks.val := by rw [j1.1]
                  simp only [ht3] at ha hc
                  simp only [specSpan, ha, hc]
                rw [← hsp]
                first
                  | exact try_means false (viewOf s5) id val val1 val2 val3 ⟨a, c⟩ bs hs os fs
                      parts.body.val parts.handlers.val tail.orelse.val tail.finalbody.val K hnode sb m1 sh m2
                      so m3 sf m4
                  | exact try_means true (viewOf s5) id val val1 val2 val3 ⟨a, c⟩ bs hs os fs
                      parts.body.val parts.handlers.val tail.orelse.val tail.finalbody.val K hnode sb m1 sh m2
                      so m3 sf m4

end seedbed_python.parser
