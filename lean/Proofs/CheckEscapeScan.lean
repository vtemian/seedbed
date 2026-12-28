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

private theorem no_escape_loop_eq (source : Slice U8) (e pos : Usize) (clean bytes : Bool)
    (bound : e.val ≤ source.length) :
    check.no_escape_loop source e pos clean ⦃ r => r = true → clean = true ∧
      ∀ f, Spec.Check.scanEscapes (parser.specSrc source) e.val bytes f pos.val = false ⦄ := by
  unfold check.no_escape_loop
  split
  next inside =>
    step as ⟨byte, hb⟩
    step as ⟨j, hj⟩
    refine WP.spec_mono (no_escape_loop_eq source e j _ bytes bound) ?_
    intro r hr yes
    obtain ⟨both, rest⟩ := hr yes
    rw [Bool.and_eq_true] at both
    obtain ⟨prior, hne⟩ := both
    have here : pos.val < source.val.length := by scalar_tac
    have clear : Spec.Check.byteAt (parser.specSrc source) pos.val ≠ 92 := by
      rw [byteAt_eq]
      simpa [List.getElem!_eq_getElem?_getD, here, hb, bne_iff_ne, u8_eq_iff] using hne
    have lt : pos.val < e.val := by scalar_tac
    refine ⟨prior, ?_⟩
    intro f
    cases f with
    | zero => rfl
    | succ f =>
      rw [Spec.Check.scanEscapes]
      simp only [lt, ↓reduceIte, beq_iff_eq, clear]
      rw [← hj]
      exact rest f
  next outside =>
    rw [WP.spec_ok]
    refine fun yes => ⟨yes, ?_⟩
    have past : ¬ pos.val < e.val := by scalar_tac
    intro f
    cases f <;> simp [Spec.Check.scanEscapes, past]
termination_by e.val - pos.val
decreasing_by scalar_decr_tac

private theorem no_escape_eq (source : Slice U8) (start e : Usize) (bytes : Bool) :
    check.no_escape source start e ⦃ r => r = true →
      Spec.Check.escapesBad (parser.specSrc source) start.val e.val bytes = false ⦄ := by
  unfold check.no_escape
  dsimp only
  split
  · simp
  split
  · simp
  step as ⟨width, hw⟩
  split
  · simp
  refine WP.spec_mono (no_escape_loop_eq source e start true bytes (by scalar_tac)) ?_
  intro r hr yes
  exact (hr yes).2 _

theorem scan_escapes_eq (source : Slice U8) (start e : Usize) (bytes : Bool) :
    check.scan_escapes source start e bytes ⦃ r =>
      ScanEq r (Spec.Check.escapesBad (parser.specSrc source) start.val e.val bytes) ⦄ := by
  unfold check.scan_escapes
  step with no_escape_eq source start e bytes as ⟨clean, hc⟩
  split
  next yes =>
    rw [WP.spec_ok]
    exact hc yes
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
