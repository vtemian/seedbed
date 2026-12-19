import Proofs.Spec
import Proofs.Cursor
open Aeneas Aeneas.Std Result
open seedbed_python.lexer.cursor (Blank blank_trans blank_empty)

namespace seedbed_python.lexer.indentation

def ScanInv (source : Slice U8) (start : Nat) (scan : Scan) : Prop :=
  start ≤ scan.line.val ∧ scan.line.val ≤ scan.«end».val ∧ scan.«end».val ≤ source.length ∧
  Blank source start scan.line.val ∧ Blank source start scan.«end».val ∧
  (scan.«end».val = start → scan.column.tab_to_eight.val = 0 ∧ scan.joined.val = 0)

@[step]
theorem zero_column_spec :
  zero_column ⦃ c => c.tab_to_eight.val = 0 ∧ c.tab_as_one.val = 0 ⦄ := by
  unfold zero_column
  simp

theorem advance_spec (column : Column) (byte : U8) (pos : Usize) :
  advance column byte pos ⦃ _ => True ⦄ := by
  unfold advance
  simp only [MAX_COLUMN, TAB_SIZE, lexer.cursor.FORM_FEED]
  split
  · simp
  · split
    · simp
    · split
      · simp [zero_column]
      · split
        · step as ⟨ a, ha ⟩
          step as ⟨ b, hb ⟩
          step as ⟨ c, hc ⟩
          step as ⟨ d, hd ⟩
        · step as ⟨ a, ha ⟩
          step as ⟨ d, hd ⟩

theorem scan_step_spec (source : Slice U8) (start : Nat) (scan : Scan)
    (hi : ScanInv source start scan) (hlt : scan.«end».val < source.length)
    (hg : source.val[scan.«end».val]! = 32#u8 ∨ source.val[scan.«end».val]! = 9#u8 ∨
      source.val[scan.«end».val]! = 12#u8 ∨ source.val[scan.«end».val]! = 92#u8) :
  scan_step source scan ⦃ r => match r with
    | .Ok s => ScanInv source start s ∧ scan.«end».val < s.«end».val
    | .Err _ => True ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi
  unfold scan_step
  step as ⟨ b, hb ⟩
  have hb' : b = source.val[scan.«end».val]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show scan.«end».val < source.val.length by scalar_tac), hb]
  split
  next h92 =>
    step with lexer.cursor.continuation_end_spec source scan.«end» hlt (by rw [← hb', h92])
      as ⟨ r, hr ⟩
    step as ⟨ cf, hcf ⟩
    rcases r with e | err
    · subst hcf
      obtain ⟨g1, g2, g3⟩ := hr
      have hb2 : Blank source start e.val := blank_trans h5 g3 (by scalar_tac) (by scalar_tac)
      simp only []
      split
      · simp only [WP.spec_ok]
        exact ⟨⟨by scalar_tac, Nat.le_refl _, by scalar_tac, hb2, hb2, fun h => absurd h (by scalar_tac)⟩,
          by scalar_tac⟩
      · simp only [WP.spec_ok]
        exact ⟨⟨by scalar_tac, Nat.le_refl _, by scalar_tac, hb2, hb2, fun h => absurd h (by scalar_tac)⟩,
          by scalar_tac⟩
    · subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  next h92 =>
    step with advance_spec as ⟨ r ⟩
    step as ⟨ cf, hcf ⟩
    rcases r with c | err
    · subst hcf
      simp only []
      step as ⟨ e, he ⟩
      have hbyte : Blank source scan.«end».val (scan.«end».val + 1) := by
        apply lexer.cursor.blank_byte
        rcases hg with g | g | g | g
        · exact Or.inl g
        · exact Or.inr (Or.inl g)
        · exact Or.inr (Or.inr g)
        · exact absurd (by rw [hb', g]) h92
      have he' : e.val = scan.«end».val + 1 := by scalar_tac
      refine ⟨⟨h1, by scalar_tac, by scalar_tac, h4, ?_, fun h => absurd h (by scalar_tac)⟩, by scalar_tac⟩
      rw [he']
      exact blank_trans h5 hbyte (by scalar_tac) (Nat.le_succ _)
    · subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem scan_indentation_loop_spec (source : Slice U8) (start : Nat) (scan : Scan)
    (hi : ScanInv source start scan) :
  scan_indentation_loop source scan ⦃ r => match r with
    | .Ok s => ScanInv source start s
    | .Err _ => True ⦄ := by
  unfold scan_indentation_loop
  dsimp only
  split
  next hlt =>
    step as ⟨ b, hb ⟩
    have hb' : b = source.val[scan.«end».val]! := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show scan.«end».val < source.val.length by scalar_tac), hb]
    step with lexer.cursor.starts_gap_spec as ⟨ g, hg ⟩
    split
    next hgt =>
      step with scan_step_spec source start scan hi (by scalar_tac) (hb' ▸ hg hgt) as ⟨ r, hr ⟩
      step as ⟨ cf, hcf ⟩
      rcases r with s | err
      · subst hcf
        obtain ⟨g1, g2⟩ := hr
        exact scan_indentation_loop_spec source start s g1
      · subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    next hgt =>
      simp only [WP.spec_ok]
      exact hi
  next hlt =>
    simp only [WP.spec_ok]
    exact hi
termination_by source.length - scan.«end».val
decreasing_by
  have := hi.2.2.1
  scalar_decr_tac

private theorem four_spaces_spec (source : Slice U8) (pos : Usize)
    (h : pos.val + 4 ≤ source.length) :
    four_spaces source pos ⦃ r => r = true → ∀ j, pos.val ≤ j → j < pos.val + 4 →
      source.val[j]! = 32#u8 ⦄ := by
  unfold four_spaces
  step as ⟨b0, hb0⟩
  step as ⟨i1, hi1⟩
  step as ⟨b1, hb1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b2, hb2⟩
  step as ⟨i3, hi3⟩
  step as ⟨b3, hb3⟩
  intro htrue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := htrue
  intro j hj hj'
  have hcases : j = pos.val ∨ j = i1.val ∨ j = i2.val ∨ j = i3.val := by scalar_tac
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [cursor.getElem!_of_lt _ _ (by scalar_tac), ← hb0, h0]
  · rw [cursor.getElem!_of_lt _ _ (by scalar_tac), ← hb1, h1]
  · rw [cursor.getElem!_of_lt _ _ (by scalar_tac), ← hb2, h2]
  · rw [cursor.getElem!_of_lt _ _ (by scalar_tac), ← hb3, h3]

private theorem space_prefix_loop_spec (source : Slice U8) (start pos : Usize)
    (hs : start.val ≤ pos.val) (hb : pos.val = start.val ∨ pos.val ≤ source.length)
    (hw : pos.val - start.val ≤ 2147483647)
    (hp : ∀ j, start.val ≤ j → j < pos.val → source.val[j]! = 32#u8) :
    space_prefix_loop source start pos ⦃ e =>
      start.val ≤ e.val ∧ (e.val = start.val ∨ e.val ≤ source.length) ∧
      e.val - start.val ≤ 2147483647 ∧
      ∀ j, start.val ≤ j → j < e.val → source.val[j]! = 32#u8 ⦄ := by
  unfold space_prefix_loop
  dsimp only
  split
  · step as ⟨remaining, hr⟩
    split
    · step as ⟨width, hw'⟩
      simp only [MAX_COLUMN]
      step as ⟨limit, hl⟩
      split
      · step with four_spaces_spec source pos (by scalar_tac) as ⟨b, hg⟩
        split
        · step as ⟨next, hn⟩
          apply space_prefix_loop_spec source start next (by scalar_tac)
            (Or.inr (by scalar_tac)) (by scalar_tac)
          intro j hj hj'
          rcases Nat.lt_or_ge j pos.val with h | h
          · exact hp j hj h
          · exact hg ‹b = true› j h (by scalar_tac)
        · exact (WP.spec_ok pos).mpr ⟨hs, hb, hw, hp⟩
      · exact (WP.spec_ok pos).mpr ⟨hs, hb, hw, hp⟩
    · exact (WP.spec_ok pos).mpr ⟨hs, hb, hw, hp⟩
  · exact (WP.spec_ok pos).mpr ⟨hs, hb, hw, hp⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

theorem space_prefix_spec (source : Slice U8) (start : Usize) :
    space_prefix source start ⦃ pos =>
      start.val ≤ pos.val ∧ (pos.val = start.val ∨ pos.val ≤ source.length) ∧
      pos.val - start.val ≤ 2147483647 ∧
      ∀ j, start.val ≤ j → j < pos.val → source.val[j]! = 32#u8 ⦄ :=
  space_prefix_loop_spec source start start (Nat.le_refl _) (Or.inl rfl) (by scalar_tac)
    (by intro j hj hk; scalar_tac)

theorem scan_indentation_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_indentation source start ⦃ r => match r with
    | .Ok s => ScanInv source start.val s
    | .Err _ => True ⦄ := by
  unfold scan_indentation
  step with space_prefix_spec source start as ⟨pos, hs, hb, _, hp⟩
  step as ⟨width, hw⟩
  apply scan_indentation_loop_spec
  exact ⟨Nat.le_refl _, hs, hb.elim (fun he => he ▸ h) id, blank_empty source _,
    fun j hj hj' => Or.inl (hp j hj hj'), fun he => ⟨by dsimp only at *; scalar_tac, rfl⟩⟩

theorem final_column_spec (scan : Scan) :
  final_column scan ⦃ c => scan.column.tab_to_eight.val = 0 → scan.joined.val = 0 →
    c.tab_to_eight.val = 0 ⦄ := by
  unfold final_column
  split
  · simp only [WP.spec_ok]
    intro h _
    exact h
  · simp only [WP.spec_ok]
    intro _ h
    exact h

end seedbed_python.lexer.indentation
