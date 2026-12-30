import Proofs.CheckEscapeStep
import Proofs.CheckUnicodeName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem fixed_escape_eq (ok : Bool) (from_ width : Usize)
    (h : ok = true → from_.val + width.val ≤ Usize.max) :
    check.fixed_escape ok from_ width ⦃ r =>
      EscEq r (Spec.Check.fixedEscape ok (from_.val + width.val)) ⦄ := by
  unfold check.fixed_escape
  split
  next hok =>
    have := h hok
    step as ⟨i, hi⟩
    simp [EscEq, Spec.Check.fixedEscape, hok, hi]
  next hok =>
    simp only [WP.spec_ok]
    have : ok = false := by simpa using hok
    simp [EscEq, Spec.Check.fixedEscape, this]

theorem wide_escape_eq (source : Slice U8) (from_ e : Usize) :
    check.wide_escape source from_ e ⦃ r =>
      EscEq r (Spec.Check.fixedEscape
        (Spec.Check.hexRun (parser.specSrc source) from_.val e.val 8 &&
          Spec.Check.unicodeRangeOk (parser.specSrc source) from_.val) (from_.val + 8)) ⦄ := by
  unfold check.wide_escape
  step with hex_run_eq source from_ e 8#usize as ⟨b, hb⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with fixed_escape_eq false from_ 8#usize (by simp) as ⟨r, hr⟩
    rw [← hb, Bool.false_and]
    exact hr
  | true =>
    simp only [↓reduceIte]
    step with unicode_range_ok_eq source from_ as ⟨b2, hb2⟩
    have hle := hexRun_true_le (parser.specSrc source) e.val 8 from_.val hb.symm (by decide)
    step with fixed_escape_eq b2 from_ 8#usize (by intro _; scalar_tac) as ⟨r, hr⟩
    rw [← hb, Bool.true_and, ← hb2]
    exact hr

theorem seekClose_past (src : List Nat) (stop f pos : Nat)
    (hp : src.length ≤ pos) (hs : pos ≤ stop) (hf : stop - pos ≤ f) :
    Spec.Check.seekClose src stop f pos = stop := by
  induction f generalizing pos with
  | zero =>
    rw [Spec.Check.seekClose]
    scalar_tac
  | succ f ih =>
    rw [Spec.Check.seekClose]
    by_cases h : pos < stop
    · simp [h, byteAt_past src pos hp]
      apply ih <;> scalar_tac
    · simp [h]
      scalar_tac

theorem named_loop_eq (source : Slice U8) (e : Usize) (n : Nat) :
    ∀ pos : Usize, e.val - pos.val = n →
    check.named_escape_loop source e pos ⦃ r =>
      ∀ f, e.val - pos.val ≤ f →
        Spec.Check.seekClose (parser.specSrc source) e.val f pos.val = r.val ⦄ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro pos hn
  unfold check.named_escape_loop
  split
  next hlt =>
    step with byte_at_eq source pos as ⟨i, hi⟩
    split
    next hne =>
      step with next_text_byte_eq source pos e (by scalar_tac) as ⟨pos1, hnext, hpos1⟩
      step with ih _ (by scalar_tac) pos1 rfl as ⟨r, hr⟩
      rename_i f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
      have hne' : ¬ i.val = 125 := by simpa [bne_iff_ne, u8_eq_iff] using hne
      have hb : Spec.Check.byteAt (parser.specSrc source) pos.val ≠ 125 := by
        rw [← hi]; exact hne'
      have hlt' : pos.val < e.val := by scalar_tac
      have hc : (decide (pos.val < e.val) && (Spec.Check.byteAt (parser.specSrc source) pos.val != 125)) = true := by
        simp [hb, hlt']
      rw [Spec.Check.seekClose]
      simp only [hc, ↓reduceIte]
      rcases hpos1 with hpos1 | ⟨hp, hend⟩
      · rw [← hpos1]
        exact hr f' (by scalar_tac)
      · have he := Nat.le_trans hp (Nat.le_of_lt hlt')
        rw [← hr f' (by scalar_tac), hend,
          seekClose_past _ e.val f' _ (Nat.le_succ_of_le hp) (by scalar_tac) (by scalar_tac),
          seekClose_past _ e.val f' _ he (Nat.le_refl _) (by scalar_tac)]
    next hne =>
      simp only [WP.spec_ok]
      intro f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by scalar_tac⟩
      have hb : Spec.Check.byteAt (parser.specSrc source) pos.val = 125 := by
        have h125 : i.val = 125 := by simpa [bne_iff_ne, u8_eq_iff] using hne
        rw [← hi]; exact h125
      rw [Spec.Check.seekClose]
      simp [hb]
  next hge =>
    simp only [WP.spec_ok]
    intro f hf
    cases f with
    | zero => simp [Spec.Check.seekClose]
    | succ f =>
      rw [Spec.Check.seekClose]
      have : ¬ pos.val < e.val := by scalar_tac
      simp [this]

theorem named_escape_eq (source : Slice U8) (from_ e : Usize) :
    check.named_escape source from_ e ⦃ r =>
      EscEq r (Spec.Check.namedEscape (parser.specSrc source) from_.val e.val) ⦄ := by
  unfold check.named_escape
  split
  next hge =>
    simp only [WP.spec_ok]
    have : e.val ≤ from_.val := by scalar_tac
    simp [EscEq, Spec.Check.namedEscape, this]
  next hlt =>
    step with byte_at_eq source from_ as ⟨i, hi⟩
    have hlt' : from_.val < e.val := by scalar_tac
    split
    next hne =>
      simp only [WP.spec_ok]
      have hne' : ¬ i.val = 123 := by simpa [bne_iff_ne, u8_eq_iff] using hne
      have hb : Spec.Check.byteAt (parser.specSrc source) from_.val ≠ 123 := by
        rw [← hi]; exact hne'
      simp [EscEq, Spec.Check.namedEscape, hb]
    next hne =>
      have h123 : i.val = 123 := by simpa [bne_iff_ne, u8_eq_iff] using hne
      have hb : Spec.Check.byteAt (parser.specSrc source) from_.val = 123 := by
        rw [← hi]; exact h123
      step as ⟨pos, hpos⟩
      step with named_loop_eq source e _ pos rfl as ⟨p1, hp1⟩
      have hs := hp1 e.val (by scalar_tac)
      unfold Spec.Check.namedEscape
      simp only [hb, hlt', ge_iff_le, Nat.not_le.mpr, decide_false, Bool.false_or, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, ← hpos, hs]
      split
      next hp =>
        have hp' : p1.val < e.val := by scalar_tac
        split
        next hg =>
          have nonempty : p1.val > pos.val := by scalar_tac
          step with unicode_name_eq source pos p1 as ⟨b, hb⟩
          simp only [hp', nonempty, decide_true, Bool.true_and, ← hb]
          exact fixed_escape_eq b p1 1#usize (by intro; scalar_tac)
        next hg =>
          have empty : ¬ p1.val > pos.val := by scalar_tac
          simp [empty, EscEq]
      next hp =>
        have missing : ¬ p1.val < e.val := by scalar_tac
        simp [missing, EscEq]

end seedbed_python.checkpass
