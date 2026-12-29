import Proofs.Parser.MemoExtra
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

private def Updated (before after : List LogicalRow) (pos : Nat) (rule : Memoized) (e : Memo) : Prop :=
  ∃ hl : after.length = before.length, ∀ i (h : i < after.length) r,
    memoAt after[i] r = if i = pos ∧ r = rule then e else memoAt (before[i]'(hl ▸ h)) r

private theorem update_inline (m : MemoTable) (pos index : Usize) (rule : Memoized) (slot : MemoSlot)
    (hp : pos.val < m.rows.val.length) (hi : index.val = rule.ctorIdx)
    (hb : rule.ctorIdx < 2) :
    let row := m.rows.val[pos.val]
    let rows := m.rows.set pos { row with slots := row.slots.set index slot }
    Updated m.val (MemoTable.mk rows m.extra).val pos.val rule (decodeSlot slot) := by
  dsimp only
  refine ⟨by simp [MemoTable.val], ?_⟩
  intro i h r
  simp only [MemoTable.val, List.getElem_mapIdx, alloc.vec.Vec.set_val_eq, List.getElem_set]
  by_cases hip : pos.val = i
  · subst i
    simp only [↓reduceIte, true_and, memoAt, logicalRow]
    split
    · simp only [Array.set_val_eq, hi, List.getElem_set, memo_index_inj]
      by_cases hr : r = rule
      · subst r
        simp
      · simp [hr, Ne.symm hr]
    · have hne : r ≠ rule := by intro h; subst r; contradiction
      rw [ite_eq_right hne]
  · simp only [hip, Ne.symm hip, ↓reduceIte, false_and]

private theorem extraAt_set (xs : List ExtraRow) (j n : Nat) (row : ExtraRow) (hj : j < xs.length) :
    extraAt (xs.set j row) n = if n = j + 1 then row else extraAt xs n := by
  cases n with
  | zero => simp [extraAt]
  | succ k =>
    by_cases h : j = k
    · subst k
      simp [extraAt, hj]
    · simp [extraAt, h, Ne.symm h]

private theorem update_extra (m : MemoTable) (pos j k : Usize) (rule : Memoized) (slot : MemoSlot)
    (hv : m.Valid) (hp : pos.val < m.rows.val.length) (hj : j.val < m.extra.val.length)
    (he : m.rows.val[pos.val].extra.val = j.val + 1)
    (hb : 2 ≤ rule.ctorIdx) (hk : k.val = rule.ctorIdx - 2) :
    let extra := m.extra.set j ⟨m.extra.val[j.val].slots.set k slot⟩
    Updated m.val (MemoTable.mk m.rows extra).val pos.val rule (decodeSlot slot) := by
  dsimp only
  refine ⟨by simp [MemoTable.val], ?_⟩
  intro i h r
  have hi : i < m.rows.val.length := by simpa [MemoTable.val] using h
  simp only [MemoTable.val, List.getElem_mapIdx]
  simp only [memoAt, logicalRow, alloc.vec.Vec.set_val_eq, extraAt_set _ _ _ _ hj]
  by_cases hip : i = pos.val
  · subst i
    have old : extraAt m.extra.val (j.val + 1) = m.extra.val[j.val] := by
      simp [extraAt, List.getElem?_eq_getElem hj]
    simp only [he, ↓reduceIte, true_and, old]
    split
    · have hne : r ≠ rule := by intro h; subst r; scalar_tac
      rw [ite_eq_right hne]
    · have eq : rule.ctorIdx - 2 = r.ctorIdx - 2 ↔ r = rule := by
        rw [← memo_index_inj]
        constructor <;> intro heq <;> scalar_tac
      simp only [Array.set_val_eq, hk, List.getElem_set, eq]
      split <;> rfl
  · have hne : m.rows.val[i].extra.val ≠ j.val + 1 := by
      intro h
      exact hip (hv.unique i pos.val hi hp (by rw [h]; simp) (h.trans he.symm))
    simp only [hne, hip, ↓reduceIte, false_and]

structure StorageValid (s : Parser) : Prop where
  memo : s.memo.Valid
  openers : 0 < s.openers.val.length → string.string_openers (alloc.vec.Vec.deref s.tokens) = ok s.openers

theorem memo_put_stored (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo)
    (hv : StorageValid s) :
    memo_put s pos rule e ⦃ s' => s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      s'.patterns = s.patterns ∧ StorageValid s' ∧ ∃ hl : s'.memo.val.length = s.memo.val.length,
      ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then stored e else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ := by
  unfold memo_put
  dsimp only
  split
  · apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, hv, rfl, fun i h r => ?_⟩
    rw [memo_length] at h
    have hne : ¬ (i = pos.val ∧ r = rule) := fun hc => by rw [hc.1] at h; scalar_tac
    rw [ite_eq_right hne]
  have hp : pos.val < s.memo.rows.val.length := by scalar_tac
  step with memo_index_spec rule as ⟨index, hi⟩
  step with encode_memo_spec e as ⟨slot, hs⟩
  split
  · have hb : rule.ctorIdx < 2 := by scalar_tac
    step as ⟨row, back, hrow, hback⟩
    step as ⟨a, ha⟩
    subst hrow hback ha
    refine ⟨⟨hv.memo.set_row pos.val hp _ _ (alloc.vec.Vec.set_val_eq _ _ _) rfl, hv.openers⟩, ?_⟩
    rw [← hs]
    exact update_inline s.memo pos index rule slot hp hi hb
  · have hb : 2 ≤ rule.ctorIdx := by scalar_tac
    have := memo_index_lt rule
    step with extra_index_spec s.memo pos hv.memo hp as ⟨o, m, hv', hm, j, hp', ho, hj, he⟩
    subst ho
    step as ⟨row, back, hrow, hback⟩
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    subst hrow hback ha
    refine ⟨⟨hv'.set_extra _ (by simp), hv.openers⟩, ?_⟩
    rw [← hs, ← hm]
    exact update_extra m pos j k rule slot hv' hp' hj he hb (by rw [hk, hi])

end seedbed_python.parser
