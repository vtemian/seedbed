import Aeneas
import SeedbedPython.Funs
import Proofs.Cursor
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.number

def Ends (source : Slice U8) (start : Nat) (r : core.result.Result Usize error.LexError) : Prop :=
  ∀ e, r = .Ok e → start ≤ e.val ∧ e.val ≤ source.length

@[step]
theorem invalid_spec (offset : Usize) :
    invalid offset ⦃ r => r = error.LexError.UnexpectedByte offset ⦄ := by
  unfold invalid
  simp

theorem ends_err (source : Slice U8) (start : Nat) (err : error.LexError) :
    Ends source start (.Err err) := by
  intro e he
  cases he

theorem ends_ok (source : Slice U8) (start : Nat) (e : Usize) (h1 : start ≤ e.val)
    (h2 : e.val ≤ source.length) : Ends source start (.Ok e) := by
  intro x hx
  cases hx
  exact ⟨h1, h2⟩

theorem ends_mono (source : Slice U8) (start low : Nat) (r : core.result.Result Usize error.LexError)
    (hl : low ≤ start) (h : Ends source start r) : Ends source low r := by
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  exact ⟨Nat.le_trans hl h1, h2⟩

@[step]
theorem is_hex_digit_spec (byte : U8) :
  is_hex_digit byte ⦃ _ => True ⦄ := by
  unfold is_hex_digit
  repeat (first | split | simp)

@[step]
theorem in_radix_spec (radix : Radix) (byte : U8) :
  in_radix radix byte ⦃ _ => True ⦄ := by
  unfold in_radix
  cases radix
  all_goals step*

@[step]
theorem scan_radix_loop_spec (source : Slice U8) (radix : Radix) (pos : Usize)
    (h : pos.val ≤ source.length) :
    scan_radix_loop source radix pos ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold scan_radix_loop
  dsimp only
  split
  next =>
    step
    step
    split
    next =>
      step as ⟨pos1, hpos1⟩
      step as ⟨r, h1, h2⟩
      exact ⟨by scalar_tac, h2⟩
    next =>
      simp only [WP.spec_ok]
      exact ⟨Nat.le_refl _, h⟩
  next =>
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, h⟩
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_radix_spec (source : Slice U8) (start : Usize) (radix : Radix)
    (h : start.val ≤ source.length) :
    scan_radix source start radix ⦃ r => start.val ≤ r.val ∧ r.val ≤ source.length ⦄ :=
  scan_radix_loop_spec source radix start h

@[step]
theorem scan_groups_loop_spec (source : Slice U8) (radix : Radix) (pos : Usize)
    (h : pos.val ≤ source.length) :
    scan_groups_loop source radix pos ⦃ r => Ends source pos.val r ⦄ := by
  unfold scan_groups_loop
  dsimp only
  split
  next =>
    step
    split
    next =>
      step as ⟨i2, hi2⟩
      step
      step
      split
      next =>
        step as ⟨pos1, h1, h2⟩
        apply WP.spec_mono (scan_groups_loop_spec source radix pos1 h2)
        intro r hr
        exact ends_mono source _ _ r (by scalar_tac) hr
      next =>
        step*
        exact ends_err _ _ _
    next =>
      simp only [WP.spec_ok]
      exact ends_ok _ _ _ (Nat.le_refl _) h
  next =>
    simp only [WP.spec_ok]
    exact ends_ok _ _ _ (Nat.le_refl _) h
termination_by source.length - pos.val
decreasing_by scalar_decr_tac

@[step]
theorem scan_groups_spec (source : Slice U8) (start : Usize) (radix : Radix)
    (h : start.val ≤ source.length) :
    scan_groups source start radix ⦃ r => Ends source start.val r ⦄ := by
  unfold scan_groups
  step as ⟨pos, h1, h2⟩
  apply WP.spec_mono (scan_groups_loop_spec source radix pos h2)
  intro r hr
  exact ends_mono source _ _ r h1 hr

@[step]
theorem skip_byte_spec (source : Slice U8) (pos : Usize) (lower upper : U8)
    (h : pos.val ≤ source.length) :
    skip_byte source pos lower upper ⦃ r => pos.val ≤ r.val ∧ r.val ≤ source.length ⦄ := by
  unfold skip_byte
  step*

@[step]
theorem starts_with_loop_spec (source word : Slice U8) (pos index : Usize)
    (h : pos.val + word.length ≤ source.length) (hi : index.val ≤ word.length) :
    starts_with_loop source pos word index ⦃ _ => True ⦄ := by
  unfold starts_with_loop
  dsimp only
  split
  next hlt =>
    step as ⟨i1, hi1⟩
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    split
    · simp
    · step as ⟨index1, hindex1⟩
      exact starts_with_loop_spec source word pos index1 h (by scalar_tac)
  next hge =>
    simp
termination_by word.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem starts_with_spec (source : Slice U8) (pos : Usize) (word : Slice U8) :
    starts_with source pos word ⦃ b => b = true → pos.val + word.length ≤ source.length ⦄ := by
  unfold starts_with
  dsimp only
  split
  · simp
  · step as ⟨i2, hi2⟩
    split
    · simp
    · next hge =>
      apply WP.spec_mono (starts_with_loop_spec source word pos 0#usize (by scalar_tac) (by simp))
      intro _ _ _
      scalar_tac

@[step]
theorem word_at_spec (source : Slice U8) (pos : Usize) (word : Slice U8) :
    word_at source pos word ⦃ _ => True ⦄ := by
  unfold word_at
  step as ⟨b, hb⟩
  split
  · next ht =>
    have hle := hb ht
    step*
  · simp

@[step]
theorem keyword_follows_spec (source : Slice U8) (pos : Usize) :
    keyword_follows source pos ⦃ _ => True ⦄ := by
  unfold keyword_follows
  step*

theorem end_of_number_spec (source : Slice U8) (e : Usize) (h : e.val ≤ source.length) :
    end_of_number source e ⦃ r => Ends source e.val r ⦄ := by
  unfold end_of_number
  step*
  all_goals first
    | exact ends_ok _ _ _ (Nat.le_refl _) h
    | exact ends_err _ _ _

theorem lex_imaginary_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_imaginary source start ⦃ r => Ends source start.val r ⦄ := by
  unfold lex_imaginary
  step as ⟨i, h1, h2⟩
  apply WP.spec_mono (end_of_number_spec source i h2)
  intro r hr
  exact ends_mono source _ _ r h1 hr

theorem lex_exponent_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_exponent source start ⦃ r => Ends source start.val r ⦄ := by
  unfold lex_exponent
  step as ⟨after, ha1, ha2⟩
  split
  · exact lex_imaginary_spec source start h
  · step as ⟨digits, hd1, hd2⟩
    step
    step
    split
    · step with scan_groups_spec source digits Radix.Decimal hd2 as ⟨r, hr⟩
      rcases r with val | err
      · obtain ⟨hv1, hv2⟩ := hr val rfl
        step as ⟨cf, hcf⟩
        subst hcf
        apply WP.spec_mono (lex_imaginary_spec source val hv2)
        intro r hr2
        exact ends_mono source _ _ r (by scalar_tac) hr2
      · step as ⟨cf, hcf⟩
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ends_err _ _ _
    · split
      · step*
        exact ends_err _ _ _
      · exact end_of_number_spec source start h

theorem lex_fraction_spec (source : Slice U8) (start : Usize) (h : start.val ≤ source.length) :
    lex_fraction source start ⦃ r => Ends source start.val r ⦄ := by
  unfold lex_fraction
  step
  step
  split
  · step with scan_groups_spec source start Radix.Decimal h as ⟨r, hr⟩
    rcases r with val | err
    · obtain ⟨hv1, hv2⟩ := hr val rfl
      step as ⟨cf, hcf⟩
      subst hcf
      apply WP.spec_mono (lex_exponent_spec source val hv2)
      intro r hr2
      exact ends_mono source _ _ r hv1 hr2
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ends_err _ _ _
  · exact lex_exponent_spec source start h

@[step]
theorem only_zeros_loop_spec (source : Slice U8) (e pos : Usize) (h : e.val ≤ source.length) :
    only_zeros_loop source e pos ⦃ _ => True ⦄ := by
  unfold only_zeros_loop
  split
  · step as ⟨i, hi⟩
    split
    · split
      · simp
      · step as ⟨pos1, hpos1⟩
        exact only_zeros_loop_spec source e pos1 h
    · step as ⟨pos1, hpos1⟩
      exact only_zeros_loop_spec source e pos1 h
  · simp
termination_by e.val - pos.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem is_float_tail_spec (byte : U8) :
    is_float_tail byte ⦃ _ => True ⦄ := by
  unfold is_float_tail
  split
  all_goals simp

theorem decimal_tail_spec (source : Slice U8) (start val : Usize) (hv1 : start.val ≤ val.val)
    (hv2 : val.val ≤ source.length) :
    (do
      let after ← skip_byte source val 46#u8 46#u8
      if after > val then lex_fraction source after else lex_exponent source val)
      ⦃ r => Ends source start.val r ⦄ := by
  step as ⟨after, ha1, ha2⟩
  split
  · apply WP.spec_mono (lex_fraction_spec source after ha2)
    intro r hr
    exact ends_mono source _ _ r (by scalar_tac) hr
  · apply WP.spec_mono (lex_exponent_spec source val hv2)
    intro r hr
    exact ends_mono source _ _ r hv1 hr

@[step]
theorem lex_decimal_spec (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_decimal source start ⦃ r => Ends source (start.val + 1) r ⦄ := by
  unfold lex_decimal
  step as ⟨i, hi⟩
  step with scan_groups_spec source i Radix.Decimal (by scalar_tac) as ⟨r, hr⟩
  rcases r with val | err
  · obtain ⟨hv1, hv2⟩ := hr val rfl
    step as ⟨cf, hcf⟩
    subst hcf
    simp only []
    step
    step
    have hs : start.val + 1 ≤ val.val := by scalar_tac
    split
    · apply WP.spec_mono (decimal_tail_spec source i val hv1 hv2)
      intro r hr
      exact ends_mono source _ _ r (by scalar_tac) hr
    · step
      split
      · step
        split
        · apply WP.spec_mono (decimal_tail_spec source i val hv1 hv2)
          intro r hr
          exact ends_mono source _ _ r (by scalar_tac) hr
        · step*
          exact ends_err _ _ _
      · apply WP.spec_mono (decimal_tail_spec source i val hv1 hv2)
        intro r hr
        exact ends_mono source _ _ r (by scalar_tac) hr
  · step as ⟨cf, hcf⟩
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ends_err _ _ _

theorem lex_prefixed_spec (source : Slice U8) (start : Usize) (radix : Radix)
    (h : start.val ≤ source.length) :
    lex_prefixed source start radix ⦃ r => Ends source start.val r ⦄ := by
  unfold lex_prefixed
  step as ⟨first, hf1, hf2⟩
  step
  step
  split
  · step with scan_groups_spec source first radix hf2 as ⟨r, hr⟩
    rcases r with val | err
    · obtain ⟨hv1, hv2⟩ := hr val rfl
      step as ⟨cf, hcf⟩
      subst hcf
      simp only []
      step
      step
      split
      · step*
        exact ends_err _ _ _
      · apply WP.spec_mono (end_of_number_spec source val hv2)
        intro r hr2
        exact ends_mono source _ _ r (by scalar_tac) hr2
    · step as ⟨cf, hcf⟩
      subst hcf
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ends_err _ _ _
  · step*
    exact ends_err _ _ _

theorem prefix_radix_spec (byte : U8) :
    prefix_radix byte ⦃ r => r ≠ none → byte ≠ 0#u8 ⦄ := by
  unfold prefix_radix
  split
  all_goals simp only [WP.spec_ok]
  all_goals first
    | (intro _ hb; revert hb; decide)
    | (intro h; exact absurd rfl h)

@[step]
theorem starts_number_spec (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    starts_number source start ⦃ _ => True ⦄ := by
  unfold starts_number
  step*

theorem lex_number_spec (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    lex_number source start ⦃ r => ∀ e, r = .Ok e → start.val < e.val ∧ e.val ≤ source.length ⦄ := by
  unfold lex_number
  step as ⟨first, hfirst⟩
  split
  · step as ⟨i, hi⟩
    apply WP.spec_mono (lex_fraction_spec source i (by scalar_tac))
    intro r hr e he
    have := hr e he
    exact ⟨by scalar_tac, this.2⟩
  · split
    · step as ⟨i, hi⟩
      step with cursor.byte_at_val_spec as ⟨b, hb1, hb2⟩
      step with prefix_radix_spec b as ⟨o, ho⟩
      split
      · apply WP.spec_mono (lex_decimal_spec source start h)
        intro r hr e he
        have := hr e he
        exact ⟨by scalar_tac, this.2⟩
      · have hlt : i.val < source.length := by
          rcases Nat.lt_or_ge i.val source.length with g | g
          · exact g
          · exact absurd (hb2 g) (ho (by simp))
        step as ⟨j, hj⟩
        apply WP.spec_mono (lex_prefixed_spec source j _ (by scalar_tac))
        intro r hr e he
        have := hr e he
        exact ⟨by scalar_tac, this.2⟩
    · step*
      have := r_post e r_post1
      exact ⟨by scalar_tac, this.2⟩

end seedbed_python.lexer.number
