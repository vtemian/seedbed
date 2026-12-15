import Proofs.CheckEscapeScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem quoteLen_cases (src : List Nat) (q stop : Nat) :
    Spec.Check.quoteLen src q stop = 1 ∨
      (Spec.Check.quoteLen src q stop = 3 ∧ q + 6 ≤ stop) := by
  unfold Spec.Check.quoteLen
  dsimp only
  split
  next h =>
    right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, h.1.1⟩
  next h => left; rfl

theorem quote_len_eq (source : Slice U8) (q e : Usize) :
    check.quote_len source q e ⦃ r =>
      r.val = Spec.Check.quoteLen (parser.specSrc source) q.val e.val ⦄ := by
  unfold check.quote_len
  step with byte_at_eq source q as ⟨quote, hq⟩
  unfold Spec.Check.quoteLen
  dsimp only
  split
  next h6 =>
    step as ⟨i, hi⟩
    split
    next hle =>
      step with byte_plus_eq source q 1#usize as ⟨i1, h1⟩
      split
      next hq1 =>
        step with byte_plus_eq source q 2#usize as ⟨i2, h2⟩
        split
        next hq2 =>
          simp only [WP.spec_ok]
          have a1 : Spec.Check.byteAt (parser.specSrc source) (q.val + 1) =
              Spec.Check.byteAt (parser.specSrc source) q.val := by
            rw [← h1, ← hq]; simp [hq1]
          have a2 : Spec.Check.byteAt (parser.specSrc source) (q.val + 2) =
              Spec.Check.byteAt (parser.specSrc source) q.val := by
            rw [← h2, ← hq]; simp [hq2]
          have a3 : e.val ≥ q.val + 6 := by scalar_tac
          simp [a1, a2, a3]
        next hq2 =>
          simp only [WP.spec_ok]
          have a2 : Spec.Check.byteAt (parser.specSrc source) (q.val + 2) ≠
              Spec.Check.byteAt (parser.specSrc source) q.val := by
            rw [← h2, ← hq]; intro h; apply hq2; rw [u8_eq_iff]; exact h
          simp [a2]
      next hq1 =>
        simp only [WP.spec_ok]
        have a1 : Spec.Check.byteAt (parser.specSrc source) (q.val + 1) ≠
            Spec.Check.byteAt (parser.specSrc source) q.val := by
          rw [← h1, ← hq]; intro h; apply hq1; rw [u8_eq_iff]; exact h
        simp [a1]
    next hle =>
      simp only [WP.spec_ok]
      have a3 : ¬ e.val ≥ q.val + 6 := by scalar_tac
      simp [a3]
  next h6 =>
    simp only [WP.spec_ok]
    have a3 : ¬ e.val ≥ q.val + 6 := by scalar_tac
    simp [a3]

theorem escapesBad_self (src : List Nat) (s : Nat) (bytes : Bool) :
    Spec.Check.escapesBad src s s bytes = false := by
  simp [Spec.Check.escapesBad, Spec.Check.scanEscapes]

theorem string_escapes_eq (source : Slice U8) (tok : token.Token) :
    check.string_escapes source tok ⦃ r =>
      CheckResult (Spec.Check.stringBad (parser.specSrc source) (parser.specTok tok) = true) r ⦄ := by
  unfold check.string_escapes
  step with string_prefix_eq source tok.range.start tok.range.«end» as ⟨p, h1, h2, h3⟩
  have hst : parser.specTok tok = ⟨tok.kind, tok.range.start.val, tok.range.«end».val⟩ := rfl
  rw [hst]
  unfold Spec.Check.stringBad
  dsimp only
  rw [← h2, ← h1, ← h3]
  split
  next hraw =>
    simp only [WP.spec_ok]
    exact CheckResult.ok (by simp)
  next hraw =>
    split
    next hge =>
      simp only [WP.spec_ok]
      have hq : tok.range.«end».val ≤ p.quote_at.val := by scalar_tac
      have c1 : ¬ (tok.range.«end».val ≥ p.quote_at.val + 6) := by scalar_tac
      have hq1 : Spec.Check.quoteLen (parser.specSrc source) p.quote_at.val tok.range.«end».val = 1 := by
        rcases quoteLen_cases (parser.specSrc source) p.quote_at.val tok.range.«end».val with h | h
        · exact h
        · exfalso; scalar_tac
      rw [hq1]
      have c2 : ¬ (tok.range.«end».val ≥ p.quote_at.val + 1 + 1) := by scalar_tac
      simp only [c2, ↓reduceIte, escapesBad_self]
      exact CheckResult.ok (by simp)
    next hge =>
      have hlt : p.quote_at.val < tok.range.«end».val := by scalar_tac
      step with quote_len_eq source p.quote_at tok.range.«end» as ⟨quotes, hqs⟩
      have hq1 : quotes.val = 1 ∨ (quotes.val = 3 ∧ p.quote_at.val + 6 ≤ tok.range.«end».val) := by
        rw [hqs]; exact quoteLen_cases _ _ _
      have hb : p.quote_at.val + quotes.val ≤ tok.range.«end».val := by scalar_tac
      step as ⟨start, hstart⟩
      have hse : start.val ≤ tok.range.«end».val := by scalar_tac
      step as ⟨i, hi⟩
      rw [← hqs]
      split
      next hi2 =>
        have c : tok.range.«end».val ≥ p.quote_at.val + quotes.val + quotes.val := by scalar_tac
        step as ⟨en, hen⟩
        step with scan_escapes_eq source start en p.bytes as ⟨s, hs⟩
        simp only [c, ↓reduceIte]
        rw [← hstart, ← hen]
        exact scan_result_eq s _ hs
      next hi2 =>
        have c : ¬ (tok.range.«end».val ≥ p.quote_at.val + quotes.val + quotes.val) := by scalar_tac
        step with scan_escapes_eq source start start p.bytes as ⟨s, hs⟩
        simp only [c, ↓reduceIte]
        rw [← hstart]
        exact scan_result_eq s _ hs

end seedbed_python.checkpass
