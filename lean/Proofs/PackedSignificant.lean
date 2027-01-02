import Proofs.CheckTrivia
import Proofs.PackedTokens
open Aeneas Aeneas.Std Result

namespace seedbed_python.packed

private theorem keep_row (b : Bool) (kept : alloc.vec.Vec token.Token) (row : TokenRow)
    (h : kept.val.length < Usize.max) :
    (if b = true then (do
        let t ← row.unpack
        alloc.vec.Vec.push kept t)
      else ok kept) ⦃ k => k.val = if b = true then kept.val ++ [row.decode] else kept.val ⦄ := by
  obtain ⟨_, ht, rfl⟩ := checkpass.stream_inputs (unpack_spec row)
  simp only [ht, bind_ok]
  exact parser.push_if_eq b kept row.decode h

private theorem filter_rows (p : PackedTokens) (kept : alloc.vec.Vec token.Token) (i : Usize)
    (hi : i.val ≤ p.rows.val.length) (hk : kept.val.length ≤ i.val) :
    PackedTokens.into_significant_loop p kept i ⦃ r =>
      r.1 = p.wide ∧ r.2.val = kept.val ++
        ((p.rows.val.drop i.val).map TokenRow.decode).filter parser.Significant ⦄ := by
  unfold PackedTokens.into_significant_loop
  dsimp only
  split
  · step as ⟨row, hr⟩
    step with parser.is_significant_eq as ⟨b, hb⟩
    step with keep_row b kept row (by scalar_tac) as ⟨next, hn⟩
    step as ⟨j, hj⟩
    step with filter_rows p next j (by scalar_tac)
      (by rw [hn]; split <;> (try simp only [List.length_append, List.length_singleton]) <;> scalar_tac)
      as ⟨pair, hw, hv⟩
    refine ⟨hw, ?_⟩
    have hs : parser.Significant row.decode = b := by rw [hb]; rfl
    rw [hv, hn, hj, List.drop_eq_getElem_cons (by scalar_tac : i.val < p.rows.val.length),
      ← hr, List.map_cons, List.filter_cons, hs]
    split <;> simp_all
  · have he : p.rows.val.length ≤ i.val := by scalar_tac
    simp [WP.spec_ok, List.drop_eq_nil_of_le he]
termination_by p.rows.val.length - i.val
decreasing_by scalar_decr_tac

theorem into_significant_spec (p : PackedTokens) (hl : p.val.length ≤ Usize.max) :
    PackedTokens.into_significant p ⦃ v => v.val = p.val.filter parser.Significant ⦄ := by
  unfold PackedTokens.into_significant alloc.vec.Vec.with_capacity
  step with len_spec p hl as ⟨count, _⟩
  have capacity : (if count > 65536#usize then ok 65536#usize else ok count) ⦃ _ => True ⦄ := by
    split <;> simp
  step with capacity
  step with filter_rows p (alloc.vec.Vec.new token.Token) 0#usize (by simp) (by simp)
    as ⟨wide, kept, hw, hk⟩
  subst wide
  have hkept : kept.val = (p.rows.val.map TokenRow.decode).filter parser.Significant := by
    simpa using hk
  have room : kept.val.length + p.wide.deref.length ≤ Usize.max := by
    have bound : kept.val.length ≤ (p.rows.val.map TokenRow.decode).length := by
      rw [hkept]
      exact List.length_filter_le _ _
    have hd : p.wide.deref.val = p.wide.val := by simp [alloc.vec.Vec.deref]
    simp only [PackedTokens.val, List.length_append, List.length_map, Slice.length, hd] at bound hl ⊢
    scalar_tac
  step with parser.append_significant_eq p.wide.deref kept room as ⟨v, hv⟩
  simpa [PackedTokens.val, List.filter_append, hkept, alloc.vec.Vec.deref] using hv

theorem significant_calls (source : Slice U8) (tokens : Slice token.Token)
    (rule : parser.dispatch.Rule) (arena : tree.Tree) :
    (do
      let p ← PackedTokens.from_tokens tokens
      PackedTokens.into_significant p) ⦃ v =>
        parser.parse source tokens = parser.parse source v.deref ∧
        parser.parse_rule source tokens rule = parser.parse_rule source v.deref rule ∧
        check.check source tokens arena = check.check source v.deref arena ∧
        check.parse_checked source tokens = check.parse_checked source v.deref ⦄ := by
  step with from_tokens_spec tokens as ⟨p, hp, _⟩
  step with into_significant_spec p (by rw [hp]; scalar_tac) as ⟨v, hv⟩
  apply checkpass.filtered_calls
  simpa [alloc.vec.Vec.deref, hp] using hv.symm

end seedbed_python.packed
