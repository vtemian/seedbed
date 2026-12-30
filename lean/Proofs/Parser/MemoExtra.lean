import Proofs.Parser.MemoDirect
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem wideRow_set (wide : ExtraRow) (index : Usize) (slot : MemoSlot) (rule : Memoized) :
    wideRow ⟨wide.slots.set index slot⟩ rule =
      if index.val = rule.ctorIdx then decodeSlot slot else wideRow wide rule := by
  simp only [wideRow, Array.set_val_eq, List.getElem_set]
  split <;> rfl

private theorem set_if_spec (wide : ExtraRow) (index : Usize) (hi : index.val < 14)
    (slot : MemoSlot) (p : Prop) [Decidable p] :
    (if p then Array.update wide.slots index slot else ok wide.slots) ⦃ slots =>
      ∀ rule : Memoized, wideRow ⟨slots⟩ rule =
        if rule.ctorIdx = index.val ∧ p then decodeSlot slot else wideRow wide rule ⦄ := by
  split
  · rename_i h
    step as ⟨slots, hs⟩
    subst hs
    rename_i rule
    rw [wideRow_set wide]
    simp only [h, and_true, show index.val = rule.ctorIdx ↔ rule.ctorIdx = index.val from eq_comm]
  · rename_i h
    simp [WP.spec_ok, h]

theorem promote_spec (pos : Usize) (row : MemoRow) :
    promote pos row ⦃ wide => wideRow wide = inlineRow pos.val row ⦄ := by
  unfold promote
  step with decode_direct_spec pos row.primary as ⟨p, hp⟩
  step with encode_memo_spec p as ⟨primary, hprimary⟩
  step as ⟨old, back, hold, hback⟩
  subst hback
  have ht := tag_val
  have hspill := spill_val
  step as ⟨code, hcode⟩
  step with decode_direct_spec pos code as ⟨s, hs⟩
  step with encode_memo_spec s as ⟨saved, hsaved⟩
  step with set_if_spec ⟨(Array.repeat 14#usize EMPTY_SLOT).set 0#usize primary⟩ 1#usize (by decide)
    saved (row.saved < SPILL) as ⟨b, hb⟩
  change ∀ rule : Memoized, wideRow ⟨b⟩ rule =
    if rule.ctorIdx = 1 ∧ row.saved < SPILL then decodeSlot saved
    else wideRow ⟨emptyExtra.slots.set 0#usize primary⟩ rule at hb
  have he : row.saved < SPILL ↔ row.saved.val < 2147483648 := by
    constructor <;> intro <;> scalar_tac
  have finish (c : ExtraRow) (hc : ∀ rule : Memoized, wideRow c rule =
      if rule.ctorIdx = 3 ∧ 1073741824 ≤ row.saved.val then decodeSlot saved else wideRow ⟨b⟩ rule) :
      wideRow c = inlineRow pos.val row := by
    funext rule
    rw [hc, hb, wideRow_set emptyExtra 0#usize primary, wideRow_empty]
    simp only [inlineRow, he, hprimary, hsaved, hp, hs, stored_direct, hcode, ht,
      show (0#usize).val = 0 from rfl]
    by_cases h0 : rule.ctorIdx = 0
    · simp [h0]
    by_cases h1 : rule.ctorIdx = 1
    · simp [h1]
    simp [h0, Ne.symm h0, h1]
  split
  · have ho : 1073741824 ≤ row.saved.val := by scalar_tac
    step as ⟨c, hc⟩
    subst hc
    apply finish
    intro rule
    rw [wideRow_set ⟨b⟩ 3#usize saved, show (3#usize).val = 3 from rfl]
    simp only [ho, and_true, show 3 = rule.ctorIdx ↔ rule.ctorIdx = 3 from eq_comm]
  · have ho : ¬ 1073741824 ≤ row.saved.val := by scalar_tac
    apply (WP.spec_ok _).mpr
    apply finish
    intro rule
    simp [ho]

private theorem extraAt_push (l : List ExtraRow) (wide : ExtraRow) (n : Nat) (hn : n ≤ l.length) :
    extraAt (l ++ [wide]) n = extraAt l n := by
  unfold extraAt
  split
  · rfl
  · rw [List.getElem?_append_left (by scalar_tac : n - 1 < l.length)]

private theorem allocate_wide (m : MemoTable) (hv : m.Valid) (i : Nat)
    (hi : i < m.rows.val.length) (hz : m.rows.val[i].link = 0)
    (next : MemoRow) (hn : next.link = m.extra.val.length + 1)
    (wide : ExtraRow) (hw : wideRow wide = inlineRow i m.rows.val[i]) :
    (m.rows.val.set i next).mapIdx (logicalRow (m.extra.val ++ [wide])) = m.val := by
  unfold MemoTable.val
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_mapIdx, List.getElem_set]
  split
  · rename_i h
    subst j
    simp [logicalRow, extraAt, hz, hn, hw]
  · have hlt : j < m.rows.val.length := by simpa using hj'
    simp only [logicalRow, extraAt_push _ wide _ (hv.bounds j hlt)]

theorem extra_index_spec (m : MemoTable) (pos : Usize) (hv : m.Valid)
    (hp : pos.val < m.rows.val.length) :
    extra_index m pos ⦃ o m' => m'.Valid ∧ m'.val = m.val ∧
      ∃ (j : Usize) (h : pos.val < m'.rows.val.length),
        o = some j ∧ j.val < m'.extra.val.length ∧ m'.rows.val[pos.val].link = j.val + 1 ⦄ := by
  unfold extra_index
  step as ⟨mr, hmr⟩
  subst hmr
  have hs := spill_val
  split
  · have hn : m.rows.val[pos.val].link = m.rows.val[pos.val].saved.val + 1 := by
      unfold MemoRow.link
      rw [ite_eq_right (by scalar_tac)]
    have hb := hv.bounds pos.val hp
    rw [hn] at hb
    step with widen_exact as ⟨i, hi⟩
    exact ⟨hv, i, hp, rfl, by scalar_tac, by rw [hn, hi]⟩
  · have hz : m.rows.val[pos.val].link = 0 := (link_zero_iff _).mpr (by scalar_tac)
    have hroom := hv.room pos.val hp hz
    have hlt : m.extra.val.length < Usize.max := by scalar_tac
    step as ⟨r, hr, hbig⟩
    obtain ⟨pointer, rfl, hn⟩ := hr (by scalar_tac)
    have hnext : (MemoRow.mk SPILL pointer).link = m.extra.val.length + 1 := by
      simp only [MemoRow.link, hs, Nat.lt_irrefl, ↓reduceIte]
      scalar_tac
    step with promote_spec pos m.rows.val[pos.val] as ⟨wide, hw⟩
    step as ⟨extra, hextra⟩
    step as ⟨row, back, hrow, hback⟩
    subst hrow hback
    have hlen : extra.val.length = m.extra.val.length + 1 := by simp [hextra]
    refine ⟨hv.push pos.val hp hz ⟨SPILL, pointer⟩ _ extra (alloc.vec.Vec.set_val_eq _ _ _) hnext hlen, ?_,
      m.extra.len, by simpa using hp, rfl, ?_, ?_⟩
    · simp only [MemoTable.val, alloc.vec.Vec.set_val_eq, hextra]
      exact allocate_wide m hv pos.val hp hz _ hnext wide hw
    · scalar_tac
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
      exact hnext

end seedbed_python.parser
