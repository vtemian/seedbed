import Spec.TypeScript.Lexical.Escape

namespace Spec.TypeScript

private theorem boundedHex (src : Source) (start value limit : Nat)
    (h : (value + 1) * 16 ^ limit ≤ 65536) :
    ∃ run, hexDigits src start value limit = some run ∧ run.value < (value + 1) * 16 ^ limit := by
  induction limit generalizing start value with
  | zero => exact ⟨⟨value, start⟩, rfl, by simp⟩
  | succ limit ih =>
    have hv : value < (value + 1) * 16 ^ (limit + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    rw [hexDigits]
    split
    · exact ⟨_, rfl, hv⟩
    next step _ =>
      split
      · exact ⟨_, rfl, hv⟩
      next digit hd =>
        have hb : (value * 16 + digit + 1) * 16 ^ limit ≤ (value + 1) * 16 ^ (limit + 1) := by
          rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.succ_mul value 16, Nat.add_assoc]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (hexDigit_lt hd) _)
        have hn := Nat.le_trans hb h
        have hv' : value * 16 + digit < 65536 :=
          Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hn
        have hs : value * 16 + digit ≤ 0x10FFFF := Nat.le_trans (Nat.le_of_lt hv') (by decide)
        obtain ⟨run, he, hl⟩ := ih step.next _ hn
        exact ⟨run, by simp only [hs, ite_true, he], Nat.lt_of_lt_of_le hl hb⟩

variable {src : Source} {start width : Nat} {run : HexRun}

theorem hexDigits_short (hw : width ≤ 4) :
    ∃ r, hexDigits src start 0 width = some r ∧ r.value < 16 ^ width := by
  have h : 16 ^ width ≤ 65536 := Nat.pow_le_pow_right (by decide) hw
  simpa using boundedHex src start 0 width (by simpa using h)

theorem hexDigits_ne_none (hw : width ≤ 4) : hexDigits src start 0 width ≠ none := by
  obtain ⟨r, hr, _⟩ := hexDigits_short (src := src) (start := start) hw
  simp [hr]

theorem hexDigits_two_le (h : hexDigits src start 0 2 = some run) : run.value ≤ 255 := by
  obtain ⟨_, he, hl⟩ := hexDigits_short (src := src) (start := start) (width := 2) (by decide)
  exact Option.some.inj (he.symm.trans h) ▸ Nat.le_of_lt_succ hl

theorem hexDigits_four_le (h : hexDigits src start 0 4 = some run) : run.value ≤ 65535 := by
  obtain ⟨_, he, hl⟩ := hexDigits_short (src := src) (start := start) (width := 4) (by decide)
  exact Option.some.inj (he.symm.trans h) ▸ Nat.le_of_lt_succ hl

end Spec.TypeScript
