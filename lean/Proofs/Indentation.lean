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

theorem scan_indentation_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
  scan_indentation source start ⦃ r => match r with
    | .Ok s => ScanInv source start.val s
    | .Err _ => True ⦄ := by
  unfold scan_indentation zero_column
  simp only [Std.bind_ok]
  apply scan_indentation_loop_spec
  exact ⟨Nat.le_refl _, Nat.le_refl _, h, blank_empty source _, blank_empty source _,
    fun _ => ⟨rfl, rfl⟩⟩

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
