import Proofs.CheckEscapeNamed
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem escape_step_eq (source : Slice U8) (at_ e : Usize) (bytes : Bool) :
    check.escape_step source at_ e bytes ⦃ r =>
      EscEq r (Spec.Check.escapeStep (parser.specSrc source) at_.val e.val bytes) ⦄ := by
  unfold check.escape_step
  split
  next h1 =>
    simp only [WP.spec_ok]
    have : at_.val + 1 ≥ e.val := by scalar_tac
    simp [Spec.Check.escapeStep, this, EscEq]
  next h1 =>
    step as ⟨i, hi⟩
    split
    next h2 =>
      simp only [WP.spec_ok]
      have : at_.val + 1 ≥ e.val := by scalar_tac
      simp [Spec.Check.escapeStep, this, EscEq]
    next h2 =>
      have hn : ¬ (at_.val + 1 ≥ e.val) := by scalar_tac
      step as ⟨i1, hi1⟩
      step with byte_at_eq source i1 as ⟨letter, hl⟩
      step as ⟨from_, hfrom⟩
      have hl' : letter.val = Spec.Check.byteAt (parser.specSrc source) (at_.val + 1) := by
        rw [hl, hi1]
      unfold Spec.Check.escapeStep
      simp only [hn, ↓reduceIte, ← hl']
      split
      next hx =>
        have hx' : letter.val = 120 := by simpa [u8_eq_iff] using hx
        simp only [hx', beq_self_eq_true, ↓reduceIte]
        step with hex_run_eq source from_ e 2#usize as ⟨b, hb⟩
        step with fixed_escape_eq b from_ 2#usize (by intro hbt; have := hexRun_true_le _ _ _ _ (hb ▸ hbt) (by decide); scalar_tac) as ⟨r, hr⟩
        rw [hfrom] at hb hr
        rw [← hb]
        rw [show at_.val + 2 + 2 = at_.val + 4 by scalar_tac] at hr
        exact hr
      next hx =>
        have hx' : ¬ letter.val = 120 := by simpa [u8_eq_iff] using hx
        simp only [beq_iff_eq, hx', ↓reduceIte]
        split
        next hby =>
          simp only [WP.spec_ok, EscEq]
          scalar_tac
        next hby =>
          split
          next hu =>
            have hu' : letter.val = 117 := by simpa [u8_eq_iff] using hu
            simp only [hu', ↓reduceIte]
            step with hex_run_eq source from_ e 4#usize as ⟨b, hb⟩
            step with fixed_escape_eq b from_ 4#usize (by intro hbt; have := hexRun_true_le _ _ _ _ (hb ▸ hbt) (by decide); scalar_tac) as ⟨r, hr⟩
            rw [hfrom] at hb hr
            rw [← hb]
            rw [show at_.val + 2 + 4 = at_.val + 6 by scalar_tac] at hr
            exact hr
          next hu =>
            have hu' : ¬ letter.val = 117 := by simpa [u8_eq_iff] using hu
            simp only [hu', ↓reduceIte]
            split
            next hU =>
              have hU' : letter.val = 85 := by simpa [u8_eq_iff] using hU
              simp only [hU', ↓reduceIte]
              step with wide_escape_eq source from_ e as ⟨r, hr⟩
              rw [hfrom] at hr
              rw [show at_.val + 2 + 8 = at_.val + 10 by scalar_tac] at hr
              exact hr
            next hU =>
              have hU' : ¬ letter.val = 85 := by simpa [u8_eq_iff] using hU
              simp only [hU', ↓reduceIte]
              split
              next hN =>
                have hN' : letter.val = 78 := by simpa [u8_eq_iff] using hN
                simp only [hN', ↓reduceIte]
                step with named_escape_eq source from_ e as ⟨r, hr⟩
                rw [hfrom] at hr
                exact hr
              next hN =>
                have hN' : ¬ letter.val = 78 := by simpa [u8_eq_iff] using hN
                simp only [hN', ↓reduceIte, WP.spec_ok, EscEq]
                scalar_tac

end seedbed_python.checkpass
