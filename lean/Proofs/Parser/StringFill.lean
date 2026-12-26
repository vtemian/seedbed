import Proofs.Parser.Helpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem fill_lists_loop_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (filler : tree.NodeId) (count index : Usize) (hg : Good toks s) :
    string.fill_lists_loop s filler count index ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      (∀ e, r = .Err e → (viewOf s').Big) ∧
      (r = .Ok () → s.arena.lists.val.length + (count.val - index.val) ≤ s'.arena.lists.val.length) ⦄ := by
  unfold string.fill_lists_loop
  dsimp only
  split
  · step as ⟨r, hr1, hr2⟩
    cases r with
    | Ok x =>
      simp only []
      have hle : s.arena.lists.len.val ≤ U32.max := by
        by_contra hc'
        have h2 := hr2 (by scalar_tac)
        cases h2
      step as ⟨v, hv⟩
      step as ⟨i1, hi1⟩
      have hg' : Good toks ({ s with arena := { s.arena with lists := v } } : Parser) :=
        Good.more hg rfl rfl rfl (by simp)
      step with fill_lists_loop_spec h32 toks _ filler count i1 hg' as ⟨r2, s2, h1, h2, h3, h4⟩
      have g0 : Grow s ({ s with arena := { s.arena with lists := v } } : Parser) := by
        refine ⟨rfl, ⟨List.prefix_refl _, ?_, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩,
          fun safe => safe⟩
        show s.arena.lists.val <+: v.val
        rw [hv]
        exact List.prefix_append _ _
      refine ⟨h1, Grow.trans g0 h2, h3, fun hok => ?_⟩
      have := h4 hok
      simp only [hv, List.length_append, List.length_singleton] at this
      scalar_tac
    | Err e =>
      simp only [WP.spec_ok]
      refine ⟨hg, Grow.refl _, fun _ _ => Or.inr (Or.inl ?_), fun h => (by cases h)⟩
      show U32.max < s.arena.lists.val.length
      by_contra hc'
      obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
      cases hx
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun _ => by scalar_tac⟩
termination_by count.val - index.val
decreasing_by scalar_decr_tac

theorem fill_lists_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (filler : tree.NodeId) (count : Usize) (hg : Good toks s) :
    string.fill_lists s filler count ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      (∀ e, r = .Err e → (viewOf s').Big) ∧
      (r = .Ok () → s.arena.lists.val.length + count.val ≤ s'.arena.lists.val.length) ⦄ := by
  unfold string.fill_lists
  step with fill_lists_loop_spec h32 toks s filler count 0#usize hg as ⟨r, s', h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun h => ?_⟩
  have := h4 h
  simpa using this

end seedbed_python.parser
