import Proofs.Parser.StringHelpers2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem add_literal_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (lit : tree.Literal)
    (uni : Option tree.Literal) (hg : Good toks s) (hr : Room toks) :
    action.add_literal s lit uni ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧
        viewOf s' = (viewOf s).push ⟨.Expr (.Constant lit uni), lit.range⟩) ⦄ := by
  unfold action.add_literal action.add_with_range
  rw [track_pattern_eq, bind_ok]
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, ?_⟩⟩
    show treeView t' = _
    rw [hv]
    rfl


@[step]
theorem node_values_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (values : alloc.vec.Vec tree.NodeId) (node : tree.NodeId)
    (raw : Bool) (hg : Good toks s) (hr : Room toks) (hv : values.val.length ≤ U32.max) :
    string.node_values source s values node raw ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec tree.NodeId => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.node_values
  step as ⟨sh, hsh⟩
  split
  · step as ⟨b⟩
    split
    · simp only [WP.spec_ok, WP.uncurry', PostB]
      exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun v h => (by cases h; exact hv)⟩
    · step with room_for_spec h32 toks s node (alloc.vec.Vec.len values) 1#usize hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Continue u =>
        have hr' : r = .Ok () := by simp [hcf, unbranch]
        have h4' := h4 hr'
        simp only [alloc.vec.Vec.len_val] at h4'
        step as ⟨o⟩
        split
        · step as ⟨w, hw⟩
          simp only [PostB]
          refine ⟨h1, h2, fun _ h => (by cases h), fun x hx => ?_⟩
          cases hx
          simp only [hw, List.length_append, List.length_singleton]
          simp at h4'
          scalar_tac
        · step with add_literal_exact toks s1 _ none h1 hr as ⟨r1, s2, k1, k2, k3, k4⟩
          step as ⟨cf1, hcf1⟩
          cases cf1 with
          | Continue val =>
            have hr1 : r1 = .Ok val := by simp [hcf1, unbranch]
            step as ⟨w, hw⟩
            simp only [PostB]
            refine ⟨k1, Grow.trans h2 k2, fun _ h => (by cases h), fun x hx => ?_⟩
            cases hx
            simp only [hw, List.length_append, List.length_singleton]
            simp at h4'
            scalar_tac
          | Break res =>
            cases res with
            | Ok x => exact nomatch x
            | Err e0 =>
              have e1 : r1 = .Err e0 := by simpa [unbranch] using hcf1
              rcases k4 with ⟨he, hbig⟩ | ⟨id, hid, _⟩
              · step as ⟨r3, hr3⟩
                simp only [resErr] at hr3
                simp only [hr3, PostB]
                refine ⟨k1, Grow.trans h2 k2, fun e he' => ?_, fun v hv' => (by cases hv')⟩
                exact hbig
              · rw [hid] at e1; cases e1
      | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · step as ⟨more, hn⟩
    have hnl : more.val.length ≤ U32.max := by
      rw [hn]
      simp only [List.length_take]
      scalar_tac
    step with room_for_spec h32 toks s node (alloc.vec.Vec.len values) (alloc.vec.Vec.len more) hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      have hcap : values.val.length + (alloc.vec.Vec.deref more).length ≤ Usize.max := by
        simp only [vec_deref_length]
        scalar_tac
      step with seq_extend_spec values (alloc.vec.Vec.deref more) hcap as ⟨w, hw⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      simp only [vec_deref_length] at hw
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · step with room_for_spec h32 toks s node (alloc.vec.Vec.len values) 1#usize hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      step as ⟨w, hw⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      simp only [hw, List.length_append, List.length_singleton]
      simp at h4'
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf

theorem joined_values_loop_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (nodes : Slice tree.NodeId) (raw : Bool)
    (values : alloc.vec.Vec tree.NodeId) (index : Usize) (hg : Good toks s) (hr : Room toks)
    (hv : values.val.length ≤ U32.max) :
    string.joined_values_loop source s nodes raw values index ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec tree.NodeId => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.joined_values_loop
  dsimp only
  split
  · step as ⟨ni, hni⟩
    step with node_values_spec h32 toks source s values ni raw hg hr hv as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue v =>
      have hr' : r = .Ok v := by simp [hcf, unbranch]
      have h4' := h4 v hr'
      step as ⟨i1, hi1⟩
      step with joined_values_loop_spec h32 toks source s1 nodes raw v i1 h1 hr h4' as ⟨r2, s2, k1, k2, k3, k4⟩
      exact ⟨k1, Grow.trans h2 k2, k3, k4⟩
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · simp only [WP.spec_ok, WP.uncurry', PostB]
    exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun v h => (by cases h; exact hv)⟩
termination_by nodes.length - index.val
decreasing_by (have h := Slice.len_val nodes; scalar_decr_tac)

@[step]
theorem joined_values_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (nodes : Slice tree.NodeId) (raw : Bool)
    (hg : Good toks s) (hr : Room toks) :
    string.joined_values source s nodes raw ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec tree.NodeId => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.joined_values
  exact joined_values_loop_spec h32 toks source s nodes raw _ 0#usize hg hr (by simp)

end seedbed_python.parser
