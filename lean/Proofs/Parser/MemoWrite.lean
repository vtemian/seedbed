import Proofs.Parser.MemoExtra
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MemoUpdated (before after : List LogicalRow) (pos : Nat) (rule : Memoized) (e : Memo) : Prop :=
  ∃ hl : after.length = before.length, ∀ i (h : i < after.length) r,
    memoAt after[i] r = if i = pos ∧ r = rule then e else memoAt (before[i]'(hl ▸ h)) r

private theorem update_inline (m : MemoTable) (pos index : Usize) (rule : Memoized)
    (entry : Memo) (next : MemoRow)
    (hp : pos.val < m.rows.val.length) (hi : index.val = rule.ctorIdx)
    (hn : next.link = 0) (hz : m.rows.val[pos.val].link = 0)
    (hw : ∀ r : Memoized, inlineRow pos.val next r =
      if r.ctorIdx = index.val then stored entry else inlineRow pos.val m.rows.val[pos.val] r) :
    MemoUpdated m.val (MemoTable.mk (m.rows.set pos next) m.extra).val pos.val rule (stored entry) := by
  refine ⟨by simp [MemoTable.val], ?_⟩
  intro i h r
  simp only [MemoTable.val, List.getElem_mapIdx, alloc.vec.Vec.set_val_eq, List.getElem_set]
  by_cases hip : pos.val = i
  · subst i
    simp only [↓reduceIte, true_and, memoAt, logicalRow, hn, hz, hw, hi, memo_index_inj]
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
    (he : m.rows.val[pos.val].link = j.val + 1) (hk : k.val = rule.ctorIdx) :
    let extra := m.extra.set j ⟨m.extra.val[j.val].slots.set k slot⟩
    MemoUpdated m.val (MemoTable.mk m.rows extra).val pos.val rule (decodeSlot slot) := by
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
    have nz : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [he, nz, ↓reduceIte, true_and, old, wideRow, Array.set_val_eq, hk,
      List.getElem_set, memo_index_inj]
    by_cases hr : r = rule
    · subst r
      simp
    · simp [hr, Ne.symm hr]
  · have hne : m.rows.val[i].link ≠ j.val + 1 := by
      intro h
      exact hip (hv.unique i pos.val hi hp (by rw [h]; simp) (h.trans he.symm))
    simp only [hne, hip, ↓reduceIte, false_and]

structure StorageValid (s : Parser) : Prop where
  memo : s.memo.Valid
  openers : 0 < s.openers.val.length → string.string_openers (alloc.vec.Vec.deref s.tokens) = ok s.openers

theorem memo_put_frame (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo)
    (hv : StorageValid s) :
    memo_put s pos rule e ⦃ s' => s'.openers = s.openers ∧ s'.tokens = s.tokens ∧
      s'.arena = s.arena ∧ s'.patterns = s.patterns ∧ StorageValid s' ∧
      MemoUpdated s.memo.val s'.memo.val pos.val rule (stored e) ⦄ := by
  unfold memo_put
  dsimp only
  split
  · apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, rfl, hv, rfl, fun i h r => ?_⟩
    rw [memo_length] at h
    have hne : ¬ (i = pos.val ∧ r = rule) := fun hc => by rw [hc.1] at h; scalar_tac
    rw [ite_eq_right hne]
  have hp : pos.val < s.memo.rows.val.length := by scalar_tac
  step with memo_index_spec rule as ⟨index, hi⟩
  step as ⟨row, hrow⟩
  step with write_direct_spec pos row index e as ⟨o, ho⟩
  subst hrow
  cases o with
  | some next =>
    obtain ⟨hn, hz, hw⟩ := ho next rfl
    step as ⟨old, back, hold, hback⟩
    subst hback
    refine ⟨⟨hv.memo.set_row pos.val hp _ _ (alloc.vec.Vec.set_val_eq _ _ _)
      (hn.trans hz.symm), hv.openers⟩, ?_⟩
    exact update_inline s.memo pos index rule e next hp hi hn hz hw
  | none =>
    have := memo_index_lt rule
    step with extra_index_spec s.memo pos hv.memo hp as ⟨p, m, hv', hm, j, hp', hjp, hj, he⟩
    subst hjp
    step with encode_memo_spec e as ⟨slot, hs⟩
    step as ⟨wide, back, hwide, hback⟩
    step as ⟨a, ha⟩
    subst hwide hback ha
    refine ⟨⟨hv'.set_extra _ (by simp), hv.openers⟩, ?_⟩
    rw [← hs, ← hm]
    exact update_extra m pos j index rule slot hv' hp' hj he hi

theorem memo_put_stored (s : Parser) (pos : Usize) (rule : Memoized) (e : Memo)
    (hv : StorageValid s) :
    memo_put s pos rule e ⦃ s' => s'.tokens = s.tokens ∧ s'.arena = s.arena ∧
      s'.patterns = s.patterns ∧ StorageValid s' ∧ ∃ hl : s'.memo.val.length = s.memo.val.length,
      ∀ i (h : i < s'.memo.val.length) r,
        memoAt s'.memo.val[i] r =
          if i = pos.val ∧ r = rule then stored e else memoAt (s.memo.val[i]'(hl ▸ h)) r ⦄ :=
  WP.spec_mono (memo_put_frame s pos rule e hv) (fun _ h => h.2)

end seedbed_python.parser
