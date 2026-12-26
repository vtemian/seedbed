import Proofs.CheckEscapeFn
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def ScanEq : check.Scan → Bool → Prop
  | .Clean, b => b = false
  | .Bad _, b => b = true

theorem escapeStep_progress (src : List Nat) (at_ stop n : Nat) (bytes : Bool)
    (h : at_ < stop) (he : Spec.Check.escapeStep src at_ stop bytes = .next n) : at_ < n := by
  unfold Spec.Check.escapeStep Spec.Check.fixedEscape Spec.Check.namedEscape at he
  dsimp only at he
  split_ifs at he <;> (injection he with he; scalar_tac)

theorem scanEscapes_past (src : List Nat) (stop : Nat) (bytes : Bool) (f pos : Nat)
    (hp : src.length ≤ pos) : Spec.Check.scanEscapes src stop bytes f pos = false := by
  induction f generalizing pos with
  | zero => rfl
  | succ f ih =>
    rw [Spec.Check.scanEscapes]
    by_cases h : pos < stop
    · simp [h, byteAt_past src pos hp]
      exact ih _ (Nat.le_succ_of_le hp)
    · simp [h]

theorem escape_scan_loop_eq (source : Slice U8) (e : Usize) (bytes : Bool) (n : Nat) :
    ∀ pos : Usize, e.val - pos.val = n →
    check.scan_escapes_loop source e bytes pos ⦃ r =>
      ∀ f, e.val - pos.val ≤ f →
        ScanEq r (Spec.Check.scanEscapes (parser.specSrc source) e.val bytes f pos.val) ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pos hn
  unfold check.scan_escapes_loop
  split
  next hlt =>
    have hlt' : pos.val < e.val := by scalar_tac
    step with byte_at_eq source pos as ⟨i, hi⟩
    split
    next h92 =>
      have h92' : Spec.Check.byteAt (parser.specSrc source) pos.val = 92 := by
        rw [← hi]; simpa [u8_eq_iff] using h92
      step with escape_step_eq source pos e bytes as ⟨esc, hesc⟩
      cases esc with
      | Next next =>
        cases hse : Spec.Check.escapeStep (parser.specSrc source) pos.val e.val bytes with
        | next m =>
          rw [hse] at hesc
          have hnm : next.val = m := hesc
          have hprog := escapeStep_progress _ _ _ _ _ hlt' hse
          step with ih _ (by scalar_tac) next rfl as ⟨r, hr⟩
          rename_i f hf
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
          rw [Spec.Check.scanEscapes]
          simp only [hlt', ↓reduceIte, h92', beq_self_eq_true, hse]
          rw [← hnm]
          exact hr f' (by scalar_tac)
        | invalid =>
          rw [hse] at hesc
          exact hesc.elim
      | Invalid =>
        cases hse : Spec.Check.escapeStep (parser.specSrc source) pos.val e.val bytes with
        | next m =>
          rw [hse] at hesc
          exact hesc.elim
        | invalid =>
          simp only [WP.spec_ok]
          intro f hf
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
          rw [Spec.Check.scanEscapes]
          simp [hlt', h92', hse, ScanEq]
    next h92 =>
      have h92' : Spec.Check.byteAt (parser.specSrc source) pos.val ≠ 92 := by
        rw [← hi]; intro h; apply h92; rw [u8_eq_iff]; simpa using h
      step with next_text_byte_eq source pos e hlt' as ⟨pos1, hnext, hpos1⟩
      step with ih _ (by scalar_tac) pos1 rfl as ⟨r, hr⟩
      rename_i f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
      rw [Spec.Check.scanEscapes]
      simp only [hlt', ↓reduceIte, beq_iff_eq, h92']
      rcases hpos1 with hpos1 | ⟨hp, hend⟩
      · rw [← hpos1]
        exact hr f' (by scalar_tac)
      · have he := Nat.le_trans hp (Nat.le_of_lt hlt')
        have hr' := hr f' (by scalar_tac)
        rw [hend, scanEscapes_past _ _ _ _ _ he] at hr'
        rw [scanEscapes_past _ _ _ _ _ (Nat.le_succ_of_le hp)]
        exact hr'
  next hge =>
    simp only [WP.spec_ok]
    intro f hf
    cases f with
    | zero => simp [Spec.Check.scanEscapes, ScanEq]
    | succ f =>
      rw [Spec.Check.scanEscapes]
      have : ¬ pos.val < e.val := by scalar_tac
      simp [this, ScanEq]

theorem scan_escapes_eq (source : Slice U8) (start e : Usize) (bytes : Bool) :
    check.scan_escapes source start e bytes ⦃ r =>
      ScanEq r (Spec.Check.escapesBad (parser.specSrc source) start.val e.val bytes) ⦄ := by
  unfold check.scan_escapes
  step with escape_scan_loop_eq source e bytes _ start rfl as ⟨r, hr⟩
  exact hr _ (Nat.le_refl _)

theorem scan_result_eq (s : check.Scan) (b : Bool) (h : ScanEq s b) :
    check.scan_result s ⦃ r => CheckResult (b = true) r ⦄ := by
  unfold check.scan_result
  cases s with
  | Clean =>
    simp only [WP.spec_ok]
    have : b = false := h
    exact CheckResult.ok (by simp [this])
  | Bad o =>
    step as ⟨pe, hpe⟩
    have : b = true := h
    exact CheckResult.err this _ ⟨o, hpe⟩

end seedbed_python.checkpass
