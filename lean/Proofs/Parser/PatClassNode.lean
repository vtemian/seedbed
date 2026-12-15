import Proofs.Parser.PatClassRanges
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem class_node_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (pos e : Usize) (cls : tree.NodeId) (arguments : pattern.ClassArguments) (hg : Good toks s1)
    (hle : pos.val < e.val) (hlt : e.val ≤ toks.val.length) (cn : Spec.Node) (pn vn : List Spec.Node)
    (kn : List (Option Spec.Node))
    (hc : Means (viewOf s1) cls cn) (hmp : MeansAll (viewOf s1) arguments.patterns.val pn)
    (hmk : MeansOAll (viewOf s1) arguments.keywords.1.val kn)
    (hmv : MeansAll (viewOf s1) arguments.keywords.2.val vn)
    (hn : ∀ k ∈ kn, ∃ nm, k = some (.name .Load nm)) :
    pattern.class_node s1 pos e cls arguments ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (.matchClass cn pn (Spec.keywordNames kn) vn
          (specSpan ⟨(toks.val[pos.val]'(by scalar_tac)).range.start,
            (toks.val[e.val - 1]'(by scalar_tac)).range.«end»⟩))) ⦄ := by
  obtain ⟨pats, keys, vals⟩ := arguments
  unfold pattern.class_node
  simp only []
  step with add_list_content toks s1 (alloc.vec.Vec.deref pats) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e' =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e' rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
    have hgrow2 : (viewOf s1).Sub (viewOf s2) := g2.2
    have hK := hmk.grow hgrow2
    obtain ⟨Kk, hKk⟩ := hK
    have hkm : (alloc.vec.Vec.deref keys).val.mapM (omm (viewOf s2) Kk) = some kn := by
      have e : (alloc.vec.Vec.deref keys).val = keys.val := by simp [alloc.vec.Vec.deref]
      rw [e]
      exact hKk Kk (Nat.le_refl _)
    step with keyword_ranges_content hr.1 s2 (alloc.vec.Vec.deref keys) Kk kn hkm hn as ⟨names, hnames⟩
    step with add_identifiers_content toks s2 (alloc.vec.Vec.deref names) g1 hr as ⟨r3, t, h1, h2, h3, h4⟩
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        obtain ⟨he, hbig⟩ := h3 e' rfl
        subst he
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val3 =>
      simp only [unbranch] at hcf3
      subst hcf3
      simp only []
      obtain ⟨e3, st3, ln3⟩ := h4 val3 rfl
      step with add_list_content toks _ (alloc.vec.Vec.deref vals) h1 hr as ⟨r4, s4, i1, i2, i3, i4, i5⟩
      step as ⟨cf4, hcf4⟩
      cases cf4 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e' =>
          simp only [unbranch] at hcf4
          subst hcf4
          step*
          obtain ⟨he, hbig⟩ := i4 e' rfl
          subst he
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨i1, (g2.trans h2).trans i2, by rw [i3]; exact g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
      | Continue val4 =>
        simp only [unbranch] at hcf4
        subst hcf4
        simp only []
        obtain ⟨e4, st4, ln4⟩ := i5 val4 rfl
        step with finish_range toks s4 (.Pattern (.MatchClass cls val2 val3 val4)) pos e i1 hr hle hlt
          as ⟨r5, s5, f1, f2, f3, f4⟩
        have hgr : Grow s1 s5 := ((g2.trans h2).trans i2).trans f2
        have hmem : s5.memo = s1.memo := by rw [f3, i3]; exact g3
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
        · exact ⟨f1, hgr, hmem, Or.inl ⟨rfl, hlen⟩⟩
        · refine ⟨f1, hgr, hmem, Or.inr ⟨id, rfl, ?_, ?_⟩⟩
          · rw [viewOf_nodes hv]
            simp [hid]
          · rw [hv]
            have hsub : (viewOf s1).Sub (viewOf s4) := ((g2.trans h2).trans i2).2
            obtain ⟨Kc, hKc⟩ := hc
            obtain ⟨Kp, hKp⟩ := hmp.grow hsub
            obtain ⟨Kv, hKv⟩ := hmv.grow hsub
            have enm : Spec.keywordNames kn = List.map specSpan (alloc.vec.Vec.deref names).val := by
              simp [alloc.vec.Vec.deref, hnames]
            rw [enm]
            refine match_class_means (viewOf s4) id cls val2 val4 val3 _ pats.val vals.val
              (alloc.vec.Vec.deref names).val cn pn vn (max Kc (max Kp Kv)) (by simpa [viewOf, treeView] using hid)
              ?_ ?_ ?_ ?_ ?_ ?_
            · rw [e4, e3, e2]
              simp only [st2, ln2, vec_deref_length]
              have := slice_append (viewOf s1).lists pats.val
              exact slice_le (List.prefix_append _ _) _ _ _ (by simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this)
            · rw [e4, e3, e2]
              simp only [st4, ln4, vec_deref_length]
              have := slice_append ((viewOf s1).lists ++ pats.val) vals.val
              simpa [e2, e3, st4, ln4, ← List.append_assoc, alloc.vec.Vec.deref] using this
            · have := slice_append (viewOf s1).ids names.val
              simpa [e4, e3, e2, st3, ln3, alloc.vec.Vec.deref] using this
            · exact meaning_le_gen hsub Kc _ (Nat.le_max_left _ _) cls cn hKc
            · exact hKp _ (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            · exact hKv _ (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

end seedbed_python.parser
