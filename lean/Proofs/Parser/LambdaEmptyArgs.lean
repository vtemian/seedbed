import Proofs.Parser.LambdaParamsFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem add_node_empty (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos : Usize) (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) :
    action.add_node s kind pos pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧ ∃ range : text.TextRange,
        viewOf s' = (viewOf s).push ⟨kind, range⟩ ∧
        specSpan range = Spec.extra (specToks toks) pos.val pos.val) ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; exact hp
  have hel : pos.val ≤ s.tokens.val.length := Nat.le_of_lt hpl
  unfold action.add_node action.node_range
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_solid s pos pos hel (fun h => absurd h (Nat.lt_irrefl _)) as ⟨c, hc⟩
  rw [track_pattern_eq, bind_ok]
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp'⟩
  have hq := push_post toks s _ hg r t' hp'
  rcases hp' with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, ⟨a, c⟩, ?_, ?_⟩⟩
    · show treeView t' = _
      rw [hv]
      rfl
    · rw [extra_eq_solidStop toks pos.val pos.val (by exact Nat.le_of_lt hp)]
      have htv : s.tokens.val = toks.val := by rw [ht]
      simp only [htv] at ha hc
      simp only [specSpan, ha, hc]
      simp [List.getElem?_eq_getElem hp]

theorem empty_arguments_means (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) :
    action.empty_arguments s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id
          (.arguments [] [] none [] [] none [] (Spec.extra (specToks toks) pos.val pos.val))) ⦄ := by
  unfold action.empty_arguments action.empty_parts action.make_arguments action.split_slash
  simp only [bind_ok]
  have hnil : ∀ {α : Type}, (alloc.vec.Vec.deref (alloc.vec.Vec.new α)).val = [] := by
    intro α
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]
  step with add_list_content toks s (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) hg hr
    as ⟨r1, s1, g1, g2, g3, g4, g5⟩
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
    obtain ⟨e1, st1, ln1⟩ := g5 val rfl
    step with pair_names_content (alloc.vec.Vec.deref (alloc.vec.Vec.new NameDefaultPair)) as ⟨v, hv⟩
    have hv0 : (alloc.vec.Vec.deref v).val = [] := by
      rw [vec_deref_val', hv, hnil]
      rfl
    step with seq_extend_content (alloc.vec.Vec.new tree.NodeId) (alloc.vec.Vec.deref v)
      (by rw [show (alloc.vec.Vec.deref v).length = 0 by simp [Slice.length, hv0]]; simp [alloc.vec.Vec.new]) as ⟨positional, hpos⟩
    have hp0 : (alloc.vec.Vec.deref positional).val = [] := by
      rw [vec_deref_val', hpos, hv0]
      simp [alloc.vec.Vec.new]
    step with add_list_content toks s1 (alloc.vec.Vec.deref positional) g1 hr as ⟨r2, s2, h1, h2, h3, h4, h5⟩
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
      obtain ⟨e2, st2, ln2⟩ := h5 val1 rfl
      step with pair_defaults_content (alloc.vec.Vec.deref (alloc.vec.Vec.new NameDefaultPair)) as ⟨v1, hv1⟩
      have hv10 : (alloc.vec.Vec.deref v1).val = [] := by
        rw [vec_deref_val', hv1, hnil]
        rfl
      step with seq_extend_content (alloc.vec.Vec.new tree.NodeId) (alloc.vec.Vec.deref v1)
        (by rw [show (alloc.vec.Vec.deref v1).length = 0 by simp [Slice.length, hv10]]; simp [alloc.vec.Vec.new]) as ⟨defaults, hdef⟩
      have hd0 : (alloc.vec.Vec.deref defaults).val = [] := by
        rw [vec_deref_val', hdef, hv10]
        simp [alloc.vec.Vec.new]
      step with add_list_content toks s2 (alloc.vec.Vec.deref defaults) h1 hr as ⟨r3, s3, i1, i2, i3, i4, i5⟩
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
          exact ⟨i1, (g2.trans h2).trans i2, by rw [i3, h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        simp only []
        obtain ⟨e3, st3, ln3⟩ := i5 val2 rfl
        step with add_list_content toks s3 (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) i1 hr
          as ⟨r4, s4, j1, j2, j3, j4, j5⟩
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
            exact ⟨j1, ((g2.trans h2).trans i2).trans j2, by rw [j3, i3, h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
        | Continue val3 =>
          simp only [unbranch] at hcf3
          subst hcf3
          simp only []
          obtain ⟨e4, st4, ln4⟩ := j5 val3 rfl
          step with add_optional_list_content toks s4
            (alloc.vec.Vec.deref (alloc.vec.Vec.new (Option tree.NodeId))) j1 hr as ⟨r5, s5, l1, l2, l3, l4, l5⟩
          step as ⟨cf4, hcf4⟩
          cases cf4 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e' =>
              simp only [unbranch] at hcf4
              subst hcf4
              step*
              obtain ⟨he', hbig⟩ := l4 e' rfl
              subst he'
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              exact ⟨l1, (((g2.trans h2).trans i2).trans j2).trans l2, by rw [l3, j3, i3, h3, g3],
                Or.inl ⟨by simp [resErr], hbig⟩⟩
          | Continue val4 =>
            simp only [unbranch] at hcf4
            subst hcf4
            simp only []
            obtain ⟨e5, st5, ln5⟩ := l5 val4 rfl
            have hgrow : Grow s s5 := (((g2.trans h2).trans i2).trans j2).trans l2
            step with add_node_empty toks s5 (tree.NodeKind.Arguments
              { posonlyargs := val, args := val1, vararg := none, kwonlyargs := val3,
                kw_defaults := val4, kwarg := none, defaults := val2 }) pos l1 hr hp
              as ⟨r6, s6, m1, m2, m3, m4⟩
            refine ⟨m1, hgrow.trans m2, by rw [m3, l3, j3, i3, h3, g3], ?_⟩
            rcases m4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, range, hv, hspan⟩
            · exact Or.inl ⟨rfl, hbig⟩
            · refine Or.inr ⟨id, rfl, ?_, ?_⟩
              · rw [viewOf_nodes hv]
                simp [hid]
              · rw [hv, ← hspan]
                have n0 := hnil (α := tree.NodeId)
                have n1 := hnil (α := Option tree.NodeId)
                have hL3 : (viewOf s3).lists = (viewOf s).lists := by
                  simp only [e3, e2, e1, n0, hp0, hd0, List.append_nil]
                have hL5 : (viewOf s5).lists = (viewOf s).lists := by
                  simp only [e5, e4, hL3, n0, List.append_nil]
                have hO5 : (viewOf s5).olists = (viewOf s).olists := by
                  simp only [e5, e4, e3, e2, e1, n1, List.append_nil]
                have hl1 : (viewOf s1).lists.length = (viewOf s).lists.length := by
                  simp only [e1, n0, List.append_nil]
                have hl2 : (viewOf s2).lists.length = (viewOf s).lists.length := by
                  simp only [e2, e1, hp0, n0, List.append_nil]
                have hl3 : (viewOf s3).lists.length = (viewOf s).lists.length := by rw [hL3]
                have hl4 : (viewOf s4).lists.length = (viewOf s).lists.length := by
                  simp only [e4, hL3, n0, List.append_nil]
                have hid' : id.val = (viewOf s5).nodes.length := by simpa [viewOf, treeView] using hid
                have hs : ∀ (a : tree.NodeList), a.start.val = (viewOf s).lists.length → a.len.val = 0 →
                    slice (viewOf s5).lists a.start.val a.len.val = some [] := by
                  intro a h1' h2'
                  rw [hL5, h1', h2']
                  simpa using slice_append (viewOf s).lists []
                have hsO : ∀ (a : tree.OptionalNodeList), a.start.val = (viewOf s).olists.length →
                    a.len.val = 0 → slice (viewOf s5).olists a.start.val a.len.val = some [] := by
                  intro a h1' h2'
                  rw [hO5, h1', h2']
                  simpa using slice_append (viewOf s).olists []
                have hO4 : (viewOf s4).olists.length = (viewOf s).olists.length := by
                  simp only [e4, e3, e2, e1, n0, hp0, hd0, List.append_nil]
                have := arguments_means (viewOf s5) id val val1 val3 val2 val4 none none range [] [] [] [] [] [] [] [] [] []
                  none none hid' (hs _ (by rw [st1]) (by rw [ln1, n0]; rfl))
                  (hs _ (by rw [st2, hl1]) (by rw [ln2, hp0]; rfl))
                  (hs _ (by rw [st4, hl3]) (by rw [ln4, n0]; rfl))
                  (hs _ (by rw [st3, hl2]) (by rw [ln3, hd0]; rfl))
                  (hsO _ (by rw [st5, hO4]) (by rw [ln5, n1]; rfl)) (MeansAll.nil _) (MeansAll.nil _)
                  (MeansAll.nil _) (MeansAll.nil _) (MeansOAll.nil _) trivial trivial
                simpa using this

end seedbed_python.parser
