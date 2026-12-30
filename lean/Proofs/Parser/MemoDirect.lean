import Proofs.Parser.MemoRow
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem spill_val : SPILL.val = 2147483648 := by
  unfold SPILL
  rfl

theorem tag_val : TAG.val = 1073741824 := by
  unfold TAG
  rfl

private theorem node_limit_eq : NODE_LIMIT = ok 2097151#u32 := by
  have h : NODE_LIMIT ⦃ r => r.val = 2097151 ⦄ := by
    unfold NODE_LIMIT SPILL RADIX
    step*
  cases he : NODE_LIMIT with
  | ret v =>
    rw [he] at h
    exact congrArg ok (UScalar.eq_of_val_eq ((WP.spec_ok v).mp h))
  | vis i k => rw [he] at h; exact ((WP.spec_vis i k).mp h).elim
  | div => rw [he] at h; exact (WP.spec_div.mp h).elim

theorem decode_direct_spec (pos : Usize) (code : U32) :
    decode_direct pos code ⦃ r => r = MemoCode.decode pos.val code.val ⦄ := by
  unfold decode_direct MAX_TOKENS RADIX
  split
  · have nz : code.val ≠ 0 := by scalar_tac
    have nm : code.val ≠ 1 := by scalar_tac
    split
    · step as ⟨pair, hp⟩
      step as ⟨node, hn⟩
      step as ⟨length, hl⟩
      step with widen_exact as ⟨delta, hd⟩
      step as ⟨e, he⟩
      symm
      apply MemoCode.decode_matched
      all_goals scalar_tac
    · have large : ¬ (pos.val ≤ 1431655765 ∧ code.val ≤ 4294967295) := by scalar_tac
      rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok, MemoCode.decode, nz, nm, dite_eq_right large, ↓reduceIte]
  · split
    · rename_i hc
      subst code
      exact (WP.spec_ok _).mpr rfl
    · have h : code.val = 0 := by scalar_tac
      rw [h]
      exact (WP.spec_ok _).mpr rfl

theorem stored_direct (pos code : Nat) :
    stored (MemoCode.decode pos code) = MemoCode.decode pos code := by
  apply stored_eq
  cases h : MemoCode.decode pos code with
  | Matched n e => exact (MemoCode.decode_bounds pos code n e h).2.2
  | Unknown | NoMatch => trivial

theorem direct_code_spec (pos : Usize) (entry : Memo) :
    direct_code pos entry ⦃ code => code.val = MemoCode.encode pos.val entry ⦄ := by
  unfold direct_code
  cases entry with
  | Unknown | NoMatch => simp only [WP.spec_ok]; rfl
  | Matched node e =>
    simp only [MAX_TOKENS, node_limit_eq, bind_ok, RADIX, MemoCode.encode, MemoCode.spill]
    split
    · simp only [WP.spec_ok, spill_val]
      rw [ite_eq_right (by scalar_tac)]
    split
    · simp only [WP.spec_ok, spill_val]
      rw [ite_eq_right (by scalar_tac)]
    split
    · simp only [WP.spec_ok, spill_val]
      rw [ite_eq_right (by scalar_tac)]
    step as ⟨d, hd⟩
    step as ⟨r, hr, hbig⟩
    by_cases small : d.val ≤ U32.max
    · obtain ⟨length, rfl, hl⟩ := hr small
      simp only
      split
      · step as ⟨base, hb⟩
        step as ⟨pair, hp⟩
        step as ⟨code, hc⟩
        rw [ite_eq_left (by scalar_tac)]
        scalar_tac
      · simp only [WP.spec_ok, spill_val]
        rw [ite_eq_right (by scalar_tac)]
    · rw [hbig (by scalar_tac)]
      simp only [WP.spec_ok, spill_val]
      rw [ite_eq_right (by scalar_tac)]

private theorem direct_stored (pos code : Nat) (entry : Memo)
    (he : code = MemoCode.encode pos entry) (small : code < 2147483648) :
    MemoCode.decode pos code = stored entry := by
  have hentry : MemoCode.decode pos code = entry := by
    rw [he]
    apply MemoCode.decode_encode
    rw [← he]
    exact small
  rw [← hentry, stored_direct]

private theorem pending_word (pos : Nat) (row : MemoRow) (word : U32) (code : Nat) (e : Memo)
    (hz : row.saved.val = 0) (hw : word.val = 2147483648 + code) (small : code < 1073741824)
    (he : MemoCode.decode pos code = stored e) (r : Memoized) :
    inlineRow pos { row with saved := word } r =
      if r.ctorIdx = 3 then stored e else inlineRow pos row r := by
  have hm : word.val % 1073741824 = code := by scalar_tac
  have high : ¬ word.val < 2147483648 := by scalar_tac
  have low : 1073741824 ≤ word.val := by scalar_tac
  simp only [inlineRow, high, low, hm, he, hz, and_false, and_true, ↓reduceIte,
    Nat.zero_mod, show MemoCode.decode pos 0 = .Unknown from rfl]
  split_ifs <;> first | rfl | scalar_tac

private theorem second_word (pos : Nat) (row : MemoRow) (word : U32) (code : Nat) (e : Memo)
    (hw : word.val % 1073741824 = code) (he : MemoCode.decode pos code = stored e)
    (expr : word.val < 2147483648)
    (preserve : (word.val < 1073741824 ∧ row.saved.val < 1073741824) ∨
      (1073741824 ≤ word.val ∧ 1073741824 ≤ row.saved.val ∧ row.saved.val % 1073741824 = code))
    (r : Memoized) :
    inlineRow pos { row with saved := word } r =
      if r.ctorIdx = 1 then stored e else inlineRow pos row r := by
  simp only [inlineRow, hw, he, expr, and_true]
  rcases preserve with ⟨hl, ho⟩ | ⟨hl, ho, hc⟩
  · simp only [Nat.not_le.mpr hl, Nat.not_le.mpr ho, and_false, ↓reduceIte]
    split_ifs <;> first | rfl | scalar_tac
  · simp only [hl, ho, hc, he, and_true]
    split_ifs <;> first | rfl | scalar_tac

theorem write_direct_spec (pos : Usize) (row : MemoRow) (index : Usize) (entry : Memo) :
    write_direct pos row index entry ⦃ o => ∀ next, o = some next →
      next.link = 0 ∧ row.link = 0 ∧ ∀ r : Memoized, inlineRow pos.val next r =
        if r.ctorIdx = index.val then stored entry else inlineRow pos.val row r ⦄ := by
  unfold write_direct
  have hs := spill_val
  have ht := tag_val
  split
  · simp [WP.spec_ok]
  have hz : row.link = 0 := (link_zero_iff _).mpr (by scalar_tac)
  have saved (x : U32) : (MemoRow.mk row.primary x).link = 0 :=
    (link_zero_iff _).mpr ((link_zero_iff row).mp hz)
  split
  · have hi : index.val = 3 := by scalar_tac
    split
    · have empty : row.saved.val = 0 := by scalar_tac
      step with direct_code_spec pos entry as ⟨code, he⟩
      split
      · step as ⟨word, hw⟩
        intro next hn
        cases hn
        refine ⟨saved word, hz, ?_⟩
        rw [hi]
        exact pending_word pos.val row word code.val entry empty (by scalar_tac) (by scalar_tac)
          (direct_stored _ _ _ he (by scalar_tac))
      · simp [WP.spec_ok]
    · rw [ite_eq_left (by scalar_tac)]
      simp [WP.spec_ok]
  split
  · simp [WP.spec_ok]
  step with direct_code_spec pos entry as ⟨code, he⟩
  split
  · simp [WP.spec_ok]
  have small : code.val < 2147483648 := by scalar_tac
  have hstore := direct_stored _ _ _ he small
  clear he
  split
  · apply (WP.spec_ok _).mpr
    intro next hn
    cases hn
    refine ⟨(link_zero_iff _).mpr small, hz, ?_⟩
    have hi : index.val = 0 := by scalar_tac
    intro r
    simp only [inlineRow, hstore, hi]
    split <;> rfl
  have hi : index.val = 1 := by scalar_tac
  split
  · simp [WP.spec_ok]
  have compact : code.val < 1073741824 := by scalar_tac
  split
  · apply (WP.spec_ok _).mpr
    intro next hn
    cases hn
    refine ⟨saved code, hz, ?_⟩
    rw [hi]
    exact second_word pos.val row code code.val entry (Nat.mod_eq_of_lt compact) hstore small
      (.inl ⟨compact, by scalar_tac⟩)
  step as ⟨pending, hp⟩
  split
  · step as ⟨word, hw⟩
    intro next hn
    cases hn
    refine ⟨saved word, hz, ?_⟩
    rw [hi]
    exact second_word pos.val row word code.val entry (by scalar_tac) hstore (by scalar_tac)
      (.inr ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩)
  · simp [WP.spec_ok]

end seedbed_python.parser
