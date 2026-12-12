import Proofs.Lexical.NumberScan
import Proofs.Lexical.NumberWord

open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer.number

open parser Proofs.Lexical.Model Proofs.Lexical.NumberCanon

theorem starts_number_word (source : Slice U8) (start : Usize) (h : start.val < source.length) :
    starts_number source start ⦃ b => b = true →
      dec_digit (((specSrc source).drop start.val).getD 0 0) = true ∨
        (((specSrc source).drop start.val).getD 0 0 = 46 ∧
          dec_digit (((specSrc source).drop start.val).getD 1 0) = true) ⦄ := by
  unfold starts_number
  step as ⟨first, hfirst⟩
  have h0 : ((specSrc source).drop start.val).getD 0 0 = first.val := by
    rw [getD_drop0, seedbed_python.lexer.name.specSrc_getD source start.val h, hfirst, getElem!_pos source.val start.val h]
  step with is_digit_eq first as ⟨b, hb⟩
  split
  · next hbt =>
    rw [WP.spec_ok]
    intro _
    left
    rw [h0, ← hb]
    exact hbt
  · split
    · next h46 =>
      step as ⟨i, hi⟩
      step with name.byte_at_getD source i as ⟨i1, hi1⟩
      apply WP.spec_mono (is_digit_eq i1)
      intro b1 hb1 hbt
      right
      refine ⟨by rw [h0, h46]; rfl, ?_⟩
      rw [getD_drop, ← hi, ← hi1, ← hb1]
      exact hbt
    · rw [WP.spec_ok]
      intro hf
      cases hf

theorem lex_number_eq (source : Slice U8) (start : Usize) (h : start.val < source.length)
    (hs : starts_number source start = ok true) :
    lex_number source start ⦃ r =>
      specEnd r = (Spec.Lexical.numbers (specSrc source) start.val).map Spec.Tok.stop ⦄ := by
  have hw := starts_number_word source start h
  rw [hs, WP.spec_ok] at hw
  rw [numbers_spec, spec_w_eq _ (hw rfl)]
  exact lex_number_model source start h

end seedbed_python.lexer.number
