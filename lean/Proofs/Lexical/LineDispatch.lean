import Proofs.Lexical.LineMoves
import Proofs.Dispatch
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

variable {compact : Bool}

open Spec.Lexical Proofs.Lexical.Strings
open seedbed_python seedbed_python.lexer seedbed_python.parser
open Proofs.Lexical.Stacks (stack StackInv Moves lex_quoted_stack lex_operator_stack)

theorem prefix_starts_name : ∀ b ∈ letters, starts_name [b] = true := by decide

theorem quote_not_name (b : Nat) (hn : starts_name [b] = true) :
    (b == 39 || b == 34) = false := by
  by_cases h : b = 39
  · subst b
    contradiction
  by_cases h' : b = 34
  · subst b
    contradiction
  simp [h, h']

theorem empty_prefix (source : Slice U8) (pos : Usize) (byte : U8)
    (hlt : pos.val < source.length) (hb : byte.val = (specSrc source).getD pos.val 0)
    (hn : byte.val ∉ letters) :
    string.scan_prefix source pos = ok (pos, 0#u8) ∧
    starts_quoted (specSrc source) pos.val = (byte.val == 39 || byte.val == 34) := by
  have hd := drop_cons_getD (specSrc source) pos.val (by rw [specSrc_length]; exact hlt)
  have hf : distinct_prefix_letters [byte.val] = false := by
    cases h : distinct_prefix_letters [byte.val]
    · rfl
    · exact absurd ((dpl_snoc [] byte.val rfl).mp h).1 hn
  have hempty : string_prefix ((specSrc source).drop pos.val) = [] := by
    rw [string_prefix_run, hd, ← hb]
    simp only [Strings.run, List.nil_append, hf, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨qa, pf⟩, hpre, hqa, hpf⟩ := ok_of_spec (string.scan_prefix_eq source pos)
  rw [hempty] at hqa hpf
  have he : qa = pos := UScalar.eq_of_val_eq hqa
  have hp : pf = 0#u8 := UScalar.eq_of_val_eq hpf
  rw [hpre, he, hp, starts_quoted_eq, hempty, hb]
  exact ⟨rfl, rfl⟩

theorem lex_token_eq (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hi : IndentInv state) (hcode : text_mode (stack state) = none)
    (hlt : state.pos.val < source.length) (hroom : state.tokens.val.length < Usize.max)
    (hsize : source.length + 3 ≤ Usize.max) :
    lex_token source state ⦃ r => Steps (afterLex r) (next_token (specSrc source) (abs state)) ⦄ := by
  have hd := drop_cons_getD (specSrc source) state.pos.val (by rw [specSrc_length]; exact hlt)
  unfold next_token
  dsimp only
  rw [show (abs state).pos = state.pos.val from rfl, show (abs state).stack = stack state from rfl]
  rw [lex_token_step source state hlt]
  unfold dispatchToken emitName emitNumber
  step with index_getD source state.pos hlt as ⟨byte, hbyte⟩
  step with starts_name_eq byte as ⟨b1, hb1⟩
  have hsn : starts_name ((specSrc source).drop state.pos.val) = b1 := by
    rw [hd, hb1, hbyte]
    rfl
  have hname : starts_name [byte.val] = b1 := hb1.symm
  rw [hsn]
  cases b1
  · have hn : byte.val ∉ letters := fun hm =>
      Bool.false_ne_true (hname.symm.trans (prefix_starts_name _ hm))
    obtain ⟨hpre, hsq⟩ := empty_prefix source state.pos byte hlt hbyte hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with is_quote_eq byte as ⟨b, hb⟩
    rw [hsq, ← hb]
    cases b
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
            rw [dispatchOperator_eq source state hlt (by scalar_tac)]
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
      have hqq : (specSrc source).getD state.pos.val 0 = 39 ∨
          (specSrc source).getD state.pos.val 0 = 34 := by
        rw [← hbyte]
        simpa using hb.symm
      apply WP.spec_mono (lex_quoted_stack source state state.pos 0#u8 hs hcode hroom hsize hpre hqq)
      intro r hr
      exact moves_steps state (afterLex r) _ hr hi
  · simp only [↓reduceIte]
    step with string.prefix_letter_eq byte as ⟨l, hl⟩
    split
    · obtain ⟨⟨qa, pf⟩, hpre, hqa, -⟩ := ok_of_spec (string.scan_prefix_eq source state.pos)
      rw [hpre]
      simp only [bind_ok]
      step with name.byte_at_getD source qa as ⟨q, hq⟩
      step with is_quote_eq q as ⟨b, hb⟩
      have hsq : starts_quoted (specSrc source) state.pos.val = b := by
        rw [hb, hq, starts_quoted_eq, ← hqa]
      rw [hsq]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (name_moves source state hs hroom hlt)
        intro r hr
        have h := moves_steps state (afterLex r) _ hr hi
        rwa [map_pair] at h
      · simp only [↓reduceIte]
        have hqq : (specSrc source).getD qa.val 0 = 39 ∨ (specSrc source).getD qa.val 0 = 34 := by
          rw [← hq]
          simpa using hb.symm
        apply WP.spec_mono (lex_quoted_stack source state qa pf hs hcode hroom hsize hpre hqq)
        intro r hr
        exact moves_steps state (afterLex r) _ hr hi
    · next hz =>
      have hz' : l.val = 0 := by simpa using hz
      have hn : byte.val ∉ letters := fun hm => letter_bit_pos _ hm (hl.symm.trans hz')
      have hsq := (empty_prefix source state.pos byte hlt hbyte hn).2
      rw [hsq, quote_not_name _ hname]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_mono (name_moves source state hs hroom hlt)
      intro r hr
      have h := moves_steps state (afterLex r) _ hr hi
      rwa [map_pair] at h

end Proofs.Lexical.Lines
