import Proofs.Parser.MemoRow
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem spill_val : SPILL.val = 2147483648 := by
  unfold SPILL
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
  · simp only [WP.spec_ok]
    rfl
  · simp only [WP.spec_ok]
    rfl
  · rename_i h0 h1
    have nz : code.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
    have nm : code.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
    split
    · have large : ¬ (pos.val ≤ 1431655765 ∧ code.val ≤ 4294967295) := by scalar_tac
      simp only [WP.spec_ok, MemoCode.decode, nz, nm, dite_eq_right large, ↓reduceIte]
    step as ⟨pair, hp⟩
    step as ⟨node, hn⟩
    step as ⟨length, hl⟩
    step with widen_exact as ⟨delta, hd⟩
    step as ⟨e, he⟩
    symm
    apply MemoCode.decode_matched
    all_goals scalar_tac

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

theorem write_direct_spec (pos : Usize) (row : MemoRow) (index : Usize) (entry : Memo) :
    write_direct pos row index entry ⦃ o => ∀ next, o = some next →
      next.link = 0 ∧ row.link = 0 ∧ ∀ r : Memoized, inlineRow pos.val next r =
        if r.ctorIdx = index.val then stored entry else inlineRow pos.val row r ⦄ := by
  unfold write_direct
  have hs := spill_val
  split
  · simp [WP.spec_ok]
  have hz : row.link = 0 := (link_zero_iff _).mpr (by scalar_tac)
  split
  · simp [WP.spec_ok]
  step with direct_code_spec pos entry as ⟨code, he⟩
  split
  · simp [WP.spec_ok]
  have small : code.val < 2147483648 := by scalar_tac
  have hentry : MemoCode.decode pos.val code.val = entry := by
    rw [he]
    apply MemoCode.decode_encode
    rw [← he]
    exact small
  have hstore : MemoCode.decode pos.val code.val = stored entry := by
    rw [← hentry, stored_direct]
  clear he hentry
  split
  · apply (WP.spec_ok _).mpr
    intro next hn
    cases hn
    refine ⟨(link_zero_iff _).mpr small, hz, ?_⟩
    have hi : index.val = 0 := by scalar_tac
    intro r
    simp only [inlineRow, hstore, hi]
    split <;> rfl
  · apply (WP.spec_ok _).mpr
    intro next hn
    cases hn
    refine ⟨(link_zero_iff _).mpr ((link_zero_iff row).mp hz), hz, ?_⟩
    have hi : index.val = 1 := by scalar_tac
    intro r
    simp only [inlineRow, hstore, hi]
    split_ifs <;> first | rfl | scalar_tac

end seedbed_python.parser
