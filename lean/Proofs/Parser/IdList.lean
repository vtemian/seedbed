import Proofs.Parser.OptList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem push_identifiers_loop_content (v : alloc.vec.Vec text.TextRange) (items : Slice text.TextRange) (start : U32)
    (index : Usize) (h32 : U32.max < Usize.max) (hs : start.val ≤ v.val.length)
    (hi : index.val ≤ items.val.length) :
    tree.Tree.push_identifiers_loop v items start index ⦃ r v' => v.val <+: v'.val ∧
      (∀ e, r = .Err e → e = .TooLarge ∧ U32.max < v'.val.length) ∧
      ∀ nl, r = .Ok nl → v'.val = v.val ++ items.val.drop index.val ∧ nl.start = start ∧
        nl.len.val = v'.val.length - start.val ⦄ := by
  unfold tree.Tree.push_identifiers_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨r, hr1, hr2⟩
    cases r with
    | Ok x =>
      simp only []
      have hle : v.len.val ≤ U32.max := by
        by_contra hc'
        have h2 := hr2 (by scalar_tac)
        cases h2
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      step as ⟨i1, hi1⟩
      step with push_identifiers_loop_content w items start i1 h32 (by rw [hw]; simp; scalar_tac) (by scalar_tac) as
        ⟨r1, v1, hp1, he1, hc1⟩
      refine ⟨List.IsPrefix.trans ?_ hp1, he1, fun nl hnl => ?_⟩
      · rw [hw]
        exact List.prefix_append _ _
      · obtain ⟨c1, c2, c3⟩ := hc1 nl hnl
        refine ⟨?_, c2, c3⟩
        rw [c1, hw]
        have hd : items.val.drop index.val = items.val[index.val] :: items.val.drop (index.val + 1) :=
          List.drop_eq_getElem_cons (by scalar_tac)
        rw [hi1, hy]
        simp [hd]
    | Err e =>
      simp only [WP.spec_ok]
      refine ⟨List.prefix_refl _, fun e h => ⟨by cases h; rfl, ?_⟩, (fun nl h => by cases h)⟩
      by_contra hc'
      obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
      cases hx
  · rename_i hge
    step as ⟨r, hr1, hr2⟩
    cases r with
    | Ok x =>
      simp only []
      have hle : v.len.val ≤ U32.max := by
        by_contra hc'
        have h2 := hr2 (by scalar_tac)
        cases h2
      obtain ⟨y, hy, hyv⟩ := hr1 hle
      injection hy with hy
      subst hy
      step*
      refine ⟨List.prefix_refl _, (fun e h => by cases h), fun nl hnl => ?_⟩
      have hn : index.val = items.val.length := by scalar_tac
      injection hnl with hnl
      subst hnl
      refine ⟨by simp [hn], rfl, ?_⟩
      scalar_tac
    | Err e =>
      simp only [WP.spec_ok]
      refine ⟨List.prefix_refl _, fun e h => ⟨by cases h; rfl, ?_⟩, (fun nl h => by cases h)⟩
      by_contra hc'
      obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
      cases hx
termination_by items.length - index.val
decreasing_by scalar_decr_tac

theorem push_identifiers_content (t : tree.Tree) (items : Slice text.TextRange) (h32 : U32.max < Usize.max) :
    tree.Tree.push_identifiers t items ⦃ r t' => (treeView t).Sub (treeView t') ∧ t'.nodes = t.nodes ∧
      (∀ e, r = .Err e → e = .TooLarge ∧ (treeView t').Big) ∧
      ∀ nl, r = .Ok nl → t'.identifiers.val = t.identifiers.val ++ items.val ∧
        t'.lists = t.lists ∧ t'.cmp_operators = t.cmp_operators ∧ t'.optional_lists = t.optional_lists ∧ nl.start.val = t.identifiers.val.length ∧ nl.len.val = items.val.length ⦄ := by
  unfold tree.Tree.push_identifiers
  step as ⟨r, hr1, hr2⟩
  cases r with
  | Ok x =>
    simp only []
    have hle : t.identifiers.len.val ≤ U32.max := by
      by_contra hc'
      have h2 := hr2 (by scalar_tac)
      cases h2
    obtain ⟨y, hy, hyv⟩ := hr1 hle
    injection hy with hy
    subst hy
    step with push_identifiers_loop_content t.identifiers items x 0#usize h32 (by scalar_tac) (by scalar_tac) as
      ⟨r1, v1, hp1, he1, hc1⟩
    refine ⟨⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, hp1⟩, fun e h => ⟨(he1 e h).1, Or.inr (Or.inr (Or.inr (Or.inr (he1 e h).2)))⟩,
      fun nl hnl => ?_⟩
    obtain ⟨c1, c2, c3⟩ := hc1 nl hnl
    refine ⟨by simpa using c1, ?_, ?_⟩
    · rw [c2]; scalar_tac
    · have := List.IsPrefix.length_le hp1
      rw [c3, c1]
      simp
      scalar_tac
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨View.Sub.refl _, rfl, fun e h => ⟨by cases h; rfl, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩, (fun nl h => by cases h)⟩
    show U32.max < t.identifiers.val.length
    by_contra hc'
    obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
    cases hx

@[step]
theorem push_identifiers_spec (t : tree.Tree) (items : Slice text.TextRange)
    (h32 : U32.max < Usize.max) :
    tree.Tree.push_identifiers t items ⦃ r t' => (treeView t).Sub (treeView t') ∧ t'.nodes = t.nodes ∧
      ∀ e, r = .Err e → (treeView t').Big ⦄ :=
  WP.spec_mono (push_identifiers_content t items h32) (by
    rintro ⟨r, t'⟩ h
    exact ⟨h.1, h.2.1, fun e he => (h.2.2.1 e he).2⟩)

theorem add_identifiers_content (toks : alloc.vec.Vec token.Token) (s : Parser)
    (items : Slice text.TextRange) (hg : Good toks s) (hr : Room toks) :
    tree.Tree.push_identifiers s.arena items ⦃ r t' => Good toks { s with arena := t' } ∧
      Grow s { s with arena := t' } ∧ ({ s with arena := t' } : Parser).memo = s.memo ∧
      (∀ e, r = .Err e → e = .TooLarge ∧ (viewOf { s with arena := t' }).Big) ∧
      ∀ nl, r = .Ok nl →
        viewOf { s with arena := t' } = ⟨(viewOf s).nodes, (viewOf s).lists, (viewOf s).ops, (viewOf s).olists, (viewOf s).ids ++ items.val⟩ ∧
        nl.start.val = (viewOf s).ids.length ∧ nl.len.val = items.val.length ⦄ := by
  step with push_identifiers_content s.arena items hr.1 as ⟨r, t', hs, hn, he, hc⟩
  obtain ⟨l1, l2, l3⟩ := list_post toks s hg t' hs hn
  refine ⟨l1, l2, he, fun nl hnl => ?_⟩
  obtain ⟨c1, c2, c2', c2'', c3, c4⟩ := hc nl hnl
  refine ⟨?_, c3, c4⟩
  simp only [viewOf, treeView, hn, c1, c2, c2', c2'']

end seedbed_python.parser
