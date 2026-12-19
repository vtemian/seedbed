import Proofs.Indentation
import Proofs.Lexical.LineTokens
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings
open seedbed_python seedbed_python.lexer seedbed_python.parser

def colRes : core.result.Result indentation.Column error.LexError → Except LexError Column
  | .Ok c => .ok (colOf c)
  | .Err e => .error (specErr e)

def leadRes : core.result.Result indentation.Scan error.LexError → Except LexError Leading
  | .Ok sc => .ok (leadOf sc)
  | .Err e => .error (specErr e)

def leadStep (s : List Nat) (l : Leading) (b : Nat) : Except LexError Leading :=
  if b == 92 then
    (line_joining s l.stop).map fun e =>
      { l with stop := e, line := e,
               cont_line_col := if l.cont_line_col == 0 then l.column.tab_to_eight
                                else l.cont_line_col }
  else if too_wide l.column then .error (.IndentTooWide l.stop)
  else .ok { l with stop := l.stop + 1, column := next_column l.column b }

theorem tab_column (c : Nat) : c + 8 - c % 8 = (c / 8 + 1) * 8 := by
  have h1 := Nat.div_add_mod c 8
  have h2 := Nat.mod_lt c (show 0 < 8 by decide)
  scalar_tac

theorem is_tab (c : Nat) : is '\t' c = (c == 9) := rfl

theorem advance_eq (column : indentation.Column) (byte : U8) (pos : Usize) :
    indentation.advance column byte pos ⦃ r => colRes r =
      if too_wide (colOf column) then .error (.IndentTooWide pos.val)
      else .ok (next_column (colOf column) byte.val) ⦄ := by
  unfold indentation.advance
  simp only [indentation.MAX_COLUMN, indentation.TAB_SIZE, cursor.FORM_FEED]
  split
  next h1 =>
    have g : too_wide (colOf column) = true := by
      simp only [too_wide, colOf, MAX_COLUMN, Bool.or_eq_true]
      left
      scalar_tac
    simp only [g, ↓reduceIte, WP.spec_ok, colRes, specErr]
  next h1 =>
    split
    next h2 =>
      have g : too_wide (colOf column) = true := by
        simp only [too_wide, colOf, MAX_COLUMN, Bool.or_eq_true]
        right
        scalar_tac
      simp only [g, ↓reduceIte, WP.spec_ok, colRes, specErr]
    next h2 =>
      have g : too_wide (colOf column) = false := by
        simp only [too_wide, colOf, MAX_COLUMN, Bool.or_eq_false_iff]
        exact ⟨decide_eq_false (by scalar_tac), decide_eq_false (by scalar_tac)⟩
      simp only [g, Bool.false_eq_true, ↓reduceIte]
      split
      next hf =>
        have hf' : byte.val = 12 := by rw [hf]; rfl
        simp [indentation.zero_column, colRes, next_column, colOf, hf', Column.zero]
      next hf =>
        have hf' : ¬ byte.val = 12 := fun h => hf (UScalar.eq_of_val_eq h)
        split
        next ht =>
          have ht' : byte.val = 9 := by rw [ht]; rfl
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          step as ⟨c, hc⟩
          step as ⟨d, hd⟩
          simp only [colRes, next_column, colOf, ht', is_tab, beq_iff_eq, ↓reduceIte,
            tabsize, ALTTABSIZE, Nat.div_one, Except.ok.injEq]
          have h912 : ¬ (9 : Nat) = 12 := by decide
          simp only [h912, ↓reduceIte]
          simp only [Spec.Lexical.Column.mk.injEq]
          refine ⟨?_, by scalar_tac⟩
          rw [← tab_column]
          scalar_tac
        next ht =>
          have ht' : ¬ byte.val = 9 := fun h => ht (UScalar.eq_of_val_eq h)
          step as ⟨a, ha⟩
          step as ⟨d, hd⟩
          simp only [colRes, next_column, colOf, hf', ht', is_tab, beq_iff_eq, ↓reduceIte,
            Except.ok.injEq, Column.mk.injEq]
          exact ⟨by scalar_tac, by scalar_tac⟩

theorem lead_step (s : List Nat) (f : Nat) (l : Leading) (h : l.stop < s.length) :
    leading_whitespace s (f + 1) l =
      if whitespace (s.getD l.stop 0) || s.getD l.stop 0 == 92 then
        (leadStep s l (s.getD l.stop 0)).bind (leading_whitespace s f)
      else .ok l := by
  simp only [leading_whitespace]
  rw [drop_cons_getD s l.stop h]
  generalize s.getD l.stop 0 = b
  simp only [leadStep, is_backslash, whitespace_eq]
  by_cases h92 : b = 92
  · subst h92
    simp only [Bool.or_true, ↓reduceIte, beq_self_eq_true]
    cases line_joining s l.stop <;> rfl
  · have g : (b == 92) = false := by simpa using h92
    simp only [g, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> rfl
    · rfl

theorem lead_past (s : List Nat) (f : Nat) (l : Leading) (h : s.length ≤ l.stop) :
    leading_whitespace s f l = .ok l := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [leading_whitespace]
    rw [List.drop_eq_nil_of_le h]

theorem lead_step_grows (s : List Nat) (l l' : Leading) (b : Nat) (hlt : l.stop < s.length)
    (h : leadStep s l b = .ok l') : l.stop < l'.stop ∧ l'.stop ≤ s.length := by
  unfold leadStep at h
  split at h
  · cases hj : line_joining s l.stop with
    | error e => rw [hj] at h; cases h
    | ok n =>
      rw [hj] at h
      cases h
      have g := line_joining_ok s l.stop n hj
      exact ⟨g.1, Nat.le_of_lt g.2⟩
  · split at h
    · cases h
    · cases h
      exact ⟨Nat.lt_succ_self _, hlt⟩

theorem scan_step_eq (source : Slice U8) (scan : indentation.Scan)
    (hlt : scan.«end».val < source.length) :
    indentation.scan_step source scan ⦃ r =>
      leadRes r = leadStep (specSrc source) (leadOf scan) ((specSrc source).getD scan.«end».val 0) ⦄ := by
  unfold indentation.scan_step
  step with index_getD source scan.«end» hlt as ⟨b, hb⟩
  simp only [u8_eq_iff]
  split
  next h92 =>
    have g : (specSrc source).getD scan.«end».val 0 = 92 := by rw [← hb, h92]; rfl
    step with continuation_end_eq source scan.«end» g as ⟨r, hr⟩
    step as ⟨cf, hcf⟩
    simp only [leadStep, g, beq_self_eq_true, ↓reduceIte, leadOf]
    rcases r with e | x
    · rw [cf_of_ok _ cf hcf]
      simp only [specEnd] at hr
      rw [← hr]
      simp only [Except.map]
      split
      next hj =>
        have hj' : scan.joined.val = 0 := by rw [hj]; rfl
        simp [leadRes, leadOf, hj', colOf]
      next hj =>
        have hj' : ¬ scan.joined.val = 0 := fun h => hj (UScalar.eq_of_val_eq h)
        simp [leadRes, leadOf, hj']
    · rw [cf_of_err _ cf hcf]
      simp only [specEnd] at hr
      rw [← hr]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, leadRes, Except.map]
  next h92 =>
    have g : ¬ (specSrc source).getD scan.«end».val 0 = 92 := by rw [← hb]; exact h92
    step with advance_eq scan.column b scan.«end» as ⟨r, hr⟩
    step as ⟨cf, hcf⟩
    have g' : ((specSrc source).getD scan.«end».val 0 == 92) = false := by simpa using g
    simp only [leadStep, g', Bool.false_eq_true, ↓reduceIte, leadOf]
    rw [hb] at hr
    rcases r with c | x
    · rw [cf_of_ok _ cf hcf]
      step as ⟨e, he⟩
      simp only [colRes] at hr
      split at hr
      · cases hr
      · next hw =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte, leadRes, leadOf, Except.ok.injEq,
          Leading.mk.injEq]
        simp only [Except.ok.injEq] at hr
        exact ⟨by scalar_tac, trivial, hr, trivial⟩
    · rw [cf_of_err _ cf hcf]
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, leadRes]
      simp only [colRes] at hr
      split at hr
      · next hw =>
        simp only [hw, ↓reduceIte]
        simp only [Except.error.injEq] at hr ⊢
        exact hr
      · cases hr

theorem scan_indentation_loop_eq (source : Slice U8) (scan : indentation.Scan) (fuel : Nat)
    (hf : source.length - scan.«end».val ≤ fuel) :
    indentation.scan_indentation_loop source scan ⦃ r =>
      leadRes r = leading_whitespace (specSrc source) fuel (leadOf scan) ⦄ := by
  unfold indentation.scan_indentation_loop
  dsimp only
  split
  next hlt =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by scalar_tac⟩
    have hlt' : (leadOf scan).stop < (specSrc source).length := by
      rw [specSrc_length]; exact hlt
    rw [lead_step _ f _ hlt']
    step with index_getD source scan.«end» hlt as ⟨b, hb⟩
    step with starts_gap_eq as ⟨g, hg⟩
    rw [hb] at hg
    have hstop : (leadOf scan).stop = scan.«end».val := rfl
    rw [hstop]
    rw [hstop] at hlt'
    split
    next hgt =>
      rw [← hg, hgt]
      simp only [↓reduceIte]
      step with scan_step_eq source scan hlt as ⟨r, hr⟩
      step as ⟨cf, hcf⟩
      rcases r with sc | x
      · rw [cf_of_ok _ cf hcf]
        simp only [leadRes] at hr
        have hg2 := lead_step_grows _ _ _ _ hlt' hr.symm
        rw [specSrc_length] at hg2
        have hg3 : scan.«end».val < sc.«end».val ∧ sc.«end».val ≤ source.length := hg2
        rw [← hr]
        simp only [Except.bind]
        exact scan_indentation_loop_eq source sc f (by scalar_tac)
      · rw [cf_of_err _ cf hcf]
        simp only [leadRes] at hr
        rw [← hr]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok, WP.spec_ok, leadRes, Except.bind]
    next hgt =>
      have hgf : g = false := by simpa using hgt
      rw [← hg, hgf]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, leadRes]
  next hlt =>
    simp only [WP.spec_ok, leadRes]
    rw [lead_past _ _ _ (by rw [specSrc_length]; exact Nat.le_of_not_lt hlt)]
termination_by source.length - scan.«end».val
decreasing_by scalar_decr_tac

private theorem lead_spaces (s : List Nat) (start width fuel : Nat)
    (hw : width ≤ 2147483647) (hs : ∀ i, start ≤ i → i < start + width → s.getD i 0 = 32) :
    leading_whitespace s (fuel + width) ⟨start, start, Column.zero, 0⟩ =
      leading_whitespace s fuel ⟨start + width, start, ⟨width, width⟩, 0⟩ := by
  induction width generalizing fuel with
  | zero => rfl
  | succ w ih =>
    have hspace := hs (start + w) (by scalar_tac) (by scalar_tac)
    have hlt : start + w < s.length := lt_of_getD_ne s _ (by rw [hspace]; decide)
    have hok : too_wide ⟨w, w⟩ = false := by
      simp only [too_wide, MAX_COLUMN, Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (by scalar_tac), decide_eq_false (by scalar_tac)⟩
    rw [show fuel + w.succ = fuel + 1 + w by scalar_tac,
      ih (fuel + 1) (by scalar_tac) (fun i hi hj => hs i hi (by scalar_tac)),
      lead_step s fuel _ hlt]
    simp only [hspace, leadStep, hok]
    rfl

theorem scan_indentation_eq (source : Slice U8) (start : Usize) :
    indentation.scan_indentation source start ⦃ r =>
      leadRes r = leading_whitespace (specSrc source) (specSrc source).length
        ⟨start.val, start.val, Column.zero, 0⟩ ⦄ := by
  unfold indentation.scan_indentation
  step with indentation.space_prefix_spec source start as ⟨pos, hstart, hpos, hw, hs⟩
  step as ⟨width, he⟩
  have hsum : start.val + width.val = pos.val := by scalar_tac
  have hle : width.val ≤ (specSrc source).length := by
    rw [specSrc_length]
    rcases hpos with h | h <;> scalar_tac
  have hspace : ∀ i, start.val ≤ i → i < start.val + width.val →
      (specSrc source).getD i 0 = 32 := by
    intro i hi hj
    rw [getD_val, hs i hi (by scalar_tac)]
    rfl
  have h := lead_spaces (specSrc source) start.val width.val
    ((specSrc source).length - width.val) (by scalar_tac) hspace
  rw [Nat.sub_add_cancel hle, hsum] at h
  rw [h]
  exact scan_indentation_loop_eq source _ _ (by dsimp only; rw [specSrc_length]; scalar_tac)

theorem final_column_eq (scan : indentation.Scan) :
    indentation.final_column scan ⦃ c => colOf c = indentation_level (leadOf scan) ⦄ := by
  unfold indentation.final_column
  split
  next hj =>
    have hj' : scan.joined.val = 0 := by rw [hj]; rfl
    simp [indentation_level, leadOf, hj']
  next hj =>
    have hj' : ¬ scan.joined.val = 0 := fun h => hj (UScalar.eq_of_val_eq h)
    simp [indentation_level, leadOf, hj', colOf]

end Proofs.Lexical.Lines
