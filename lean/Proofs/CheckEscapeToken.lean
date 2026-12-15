import Proofs.CheckEscapeTok
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def TokPost (src : List Nat) (st : List Bool) (tok : token.Token) (nest : check.Nest)
    (r : core.result.Result Unit error.ParseError × check.Nest) : Prop :=
  (tokBad src st (parser.specTok tok) = true → ∃ o, r.1 = .Err (.InvalidSyntax o)) ∧
  (tokBad src st (parser.specTok tok) = false → r.1 = .Ok () ∧
    NestAbs r.2 (Spec.Check.stackStep src st (parser.specTok tok)) ∧
    r.2.raws.val.length ≤ nest.raws.val.length + 1)

theorem escape_token_eq (source : Slice U8) (tok : token.Token) (nest : check.Nest)
    (st : List Bool) (hinv : NestAbs nest st) (hlen : nest.raws.val.length < Usize.max) :
    check.escape_token source tok nest ⦃ r => TokPost (parser.specSrc source) st tok nest r ⦄ := by
  unfold check.escape_token
  step with kind_eq_String as ⟨b, hb⟩
  split
  next h0 =>
    have k0 : tok.kind = token.TokenKind.String := by simpa [hb] using h0
    step with string_escapes_eq source tok as ⟨r, hr⟩
    have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) =
        Spec.Check.stringBad (parser.specSrc source) (parser.specTok tok) := by
      simp [tokBad, parser.specTok, k0]
    have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st := by
      simp [Spec.Check.stackStep, parser.specTok, k0]
    have hs := cr_split hr
    refine ⟨fun h => hs.1 (by rw [← e1]; exact h), fun h => ⟨hs.2 (by rw [← e1]; exact h), ?_, ?_⟩⟩
    · rw [e2]; exact hinv
    · scalar_tac
  next h0 =>
    have n0 : ¬ tok.kind = token.TokenKind.String := by simpa [hb] using h0
    step with kind_eq_FstringStart as ⟨b1, hb1⟩
    split
    next h1 =>
      have k1 : tok.kind = token.TokenKind.FstringStart := by simpa [hb1] using h1
      step with enter_string_eq source tok nest st hinv hlen as ⟨n, hn, hn2⟩
      have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) = false := by
        simp [tokBad, parser.specTok, k1]
      have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) =
          (Spec.Check.stringPrefix (parser.specSrc source) tok.range.start.val tok.range.«end».val).raw
            :: st := by
        simp [Spec.Check.stackStep, parser.specTok, k1]
      exact ⟨fun h => by rw [e1] at h; exact absurd h (by simp), fun _ => ⟨rfl, by rw [e2]; exact hn, hn2⟩⟩
    next h1 =>
      have n1 : ¬ tok.kind = token.TokenKind.FstringStart := by simpa [hb1] using h1
      step with kind_eq_TstringStart as ⟨b2, hb2⟩
      split
      next h2 =>
        have k2 : tok.kind = token.TokenKind.TstringStart := by simpa [hb2] using h2
        step with enter_string_eq source tok nest st hinv hlen as ⟨n, hn, hn2⟩
        have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) = false := by
          simp [tokBad, parser.specTok, k2]
        have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) =
            (Spec.Check.stringPrefix (parser.specSrc source) tok.range.start.val tok.range.«end».val).raw
              :: st := by
          simp [Spec.Check.stackStep, parser.specTok, k2]
        exact ⟨fun h => by rw [e1] at h; exact absurd h (by simp), fun _ => ⟨rfl, by rw [e2]; exact hn, hn2⟩⟩
      next h2 =>
        have n2 : ¬ tok.kind = token.TokenKind.TstringStart := by simpa [hb2] using h2
        step with kind_eq_FstringEnd as ⟨b3, hb3⟩
        split
        next h3 =>
          have k3 : tok.kind = token.TokenKind.FstringEnd := by simpa [hb3] using h3
          step with leave_string_eq nest st hinv as ⟨n, hn, hn2⟩
          have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) = false := by
            simp [tokBad, parser.specTok, k3]
          have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st.tail := by
            simp [Spec.Check.stackStep, parser.specTok, k3]
          exact ⟨fun h => by rw [e1] at h; exact absurd h (by simp),
            fun _ => ⟨rfl, by rw [e2]; exact hn, by rw [hn2]; scalar_tac⟩⟩
        next h3 =>
          have n3 : ¬ tok.kind = token.TokenKind.FstringEnd := by simpa [hb3] using h3
          step with kind_eq_TstringEnd as ⟨b4, hb4⟩
          split
          next h4 =>
            have k4 : tok.kind = token.TokenKind.TstringEnd := by simpa [hb4] using h4
            step with leave_string_eq nest st hinv as ⟨n, hn, hn2⟩
            have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) = false := by
              simp [tokBad, parser.specTok, k4]
            have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st.tail := by
              simp [Spec.Check.stackStep, parser.specTok, k4]
            exact ⟨fun h => by rw [e1] at h; exact absurd h (by simp),
              fun _ => ⟨rfl, by rw [e2]; exact hn, by rw [hn2]; scalar_tac⟩⟩
          next h4 =>
            have n4 : ¬ tok.kind = token.TokenKind.TstringEnd := by simpa [hb4] using h4
            step with kind_eq_FstringMiddle as ⟨b5, hb5⟩
            split
            next h5 =>
              have k5 : tok.kind = token.TokenKind.FstringMiddle := by simpa [hb5] using h5
              step with middle_escapes_eq source tok nest st hinv as ⟨r, hr⟩
              have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) =
                  (!(st.headD false) && Spec.Check.escapesBad (parser.specSrc source)
                    tok.range.start.val tok.range.«end».val false) := by
                simp [tokBad, parser.specTok, k5]
              have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st := by
                simp [Spec.Check.stackStep, parser.specTok, k5]
              have hs := cr_split hr
              refine ⟨fun h => hs.1 (by rw [← e1]; exact h),
                fun h => ⟨hs.2 (by rw [← e1]; exact h), ?_, ?_⟩⟩
              · rw [e2]; exact hinv
              · exact Nat.le_succ _
            next h5 =>
              have n5 : ¬ tok.kind = token.TokenKind.FstringMiddle := by simpa [hb5] using h5
              step with kind_eq_TstringMiddle as ⟨b6, hb6⟩
              split
              next h6 =>
                have k6 : tok.kind = token.TokenKind.TstringMiddle := by simpa [hb6] using h6
                step with middle_escapes_eq source tok nest st hinv as ⟨r, hr⟩
                have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) =
                    (!(st.headD false) && Spec.Check.escapesBad (parser.specSrc source)
                      tok.range.start.val tok.range.«end».val false) := by
                  simp [tokBad, parser.specTok, k6]
                have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st := by
                  simp [Spec.Check.stackStep, parser.specTok, k6]
                have hs := cr_split hr
                refine ⟨fun h => hs.1 (by rw [← e1]; exact h),
                  fun h => ⟨hs.2 (by rw [← e1]; exact h), ?_, ?_⟩⟩
                · rw [e2]; exact hinv
                · exact Nat.le_succ _
              next h6 =>
                have n6 : ¬ tok.kind = token.TokenKind.TstringMiddle := by simpa [hb6] using h6
                simp only [WP.spec_ok]
                have e1 : tokBad (parser.specSrc source) st (parser.specTok tok) = false := by
                  simp [tokBad, parser.specTok, n0, n5, n6]
                have e2 : Spec.Check.stackStep (parser.specSrc source) st (parser.specTok tok) = st := by
                  simp [Spec.Check.stackStep, parser.specTok, n1, n2, n3, n4]
                exact ⟨fun h => by rw [e1] at h; exact absurd h (by simp),
                  fun _ => ⟨rfl, by rw [e2]; exact hinv, by scalar_tac⟩⟩

end seedbed_python.checkpass
