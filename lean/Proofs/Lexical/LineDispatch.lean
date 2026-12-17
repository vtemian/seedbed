import Proofs.Lexical.LineMoves
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical Proofs.Lexical.Strings
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv Moves lex_quoted_stack lex_operator_stack)

theorem lex_token_eq (source : Slice U8) (state : Lexer) (hs : StackInv state)
    (hi : IndentInv state) (hcode : text_mode (stack state) = none)
    (hlt : state.pos.val < source.length) (hroom : state.tokens.val.length < Usize.max)
    (hsize : source.length + 3 ≤ Usize.max) :
    lex_token source state ⦃ r => Steps (afterLex r) (next_token (specSrc source) (abs state)) ⦄ := by
  have hd := drop_cons_getD (specSrc source) state.pos.val (by rw [specSrc_length]; exact hlt)
  obtain ⟨⟨qa, pfx⟩, hpre, hqa, -⟩ := ok_of_spec (string.scan_prefix_eq source state.pos)
  unfold next_token
  dsimp only
  rw [show (abs state).pos = state.pos.val from rfl, show (abs state).stack = stack state from rfl]
  unfold lex_token
  step with index_getD source state.pos hlt as ⟨byte, hbyte⟩
  rw [hpre]
  simp only [bind_ok]
  step with name.byte_at_getD source qa as ⟨q, hq⟩
  step with is_quote_eq q as ⟨b, hb⟩
  have hsq : starts_quoted (specSrc source) state.pos.val = b := by
    rw [hb, hq, starts_quoted_eq, ← hqa]
  rw [hsq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with starts_name_eq byte as ⟨b1, hb1⟩
    have hsn : starts_name ((specSrc source).drop state.pos.val) = b1 := by
      rw [hd, hb1, hbyte]
      rfl
    rw [hsn]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, hn, hb2⟩ := ok_of_spec (starts_number_eq source state.pos hlt)
      rw [hn, ← hb2]
      simp only [bind_ok]
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hh : starts "#" ((specSrc source).drop state.pos.val) = (byte.val == 35) := by
          rw [hd, starts_hash, hbyte]
        rw [hh]
        by_cases h35 : byte = 35#u8
        · have hc : (specSrc source).getD state.pos.val 0 = 35 := by
            rw [← hbyte, h35]
            rfl
          simp only [h35, ↓reduceIte]
          step with lex_comment_eq source state hs hi hroom hc as ⟨l, hl⟩
          exact hl
        · have hf : (byte.val == 35) = false := by
            have : byte.val ≠ 35 := fun e => h35 (UScalar.eq_of_val_eq e)
            simp [this]
          simp only [h35, hf, Bool.false_eq_true, ↓reduceIte]
          step with is_line_end_eq byte as ⟨b3, hb3⟩
          have hle : ((specSrc source).drop state.pos.val).head?.any line_end = b3 := by
            rw [hd, hb3, hbyte]
            rfl
          rw [hle]
          cases b3
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_mono (lex_operator_stack source state hs hcode hroom hlt hsize)
            intro r hr
            exact moves_steps state (afterLex r) _ hr hi
          · simp only [↓reduceIte]
            have hl : line_end ((specSrc source).getD state.pos.val 0) = true := by
              rw [← hbyte, ← hb3]
            step with lex_newline_eq source state hs hi hroom hl as ⟨l, hl'⟩
            exact hl'
      · simp only [↓reduceIte]
        apply WP.spec_mono (number_moves source state hs hroom hlt hn)
        intro r hr
        have h := moves_steps state (afterLex r) _ hr hi
        rwa [map_pair] at h
    · simp only [↓reduceIte]
      apply WP.spec_mono (name_moves source state hs hroom hlt)
      intro r hr
      have h := moves_steps state (afterLex r) _ hr hi
      rwa [map_pair] at h
  · simp only [↓reduceIte]
    have hqq : (specSrc source).getD qa.val 0 = 39 ∨ (specSrc source).getD qa.val 0 = 34 := by
      rw [← hq]
      simpa using hb.symm
    apply WP.spec_mono (lex_quoted_stack source state qa pfx hs hcode hroom hsize hpre hqq)
    intro r hr
    exact moves_steps state (afterLex r) _ hr hi

end Proofs.Lexical.Lines
