import Proofs.Lexical.StackDispatch
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

variable {compact : Bool}

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser

theorem lex_colon_stack (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length)
    (hsize : source.length + 3 ≤ Usize.max) (h58 : (specSrc source).getD state.pos.val 0 = 58) :
    lex_colon source state ⦃ st =>
      Moves state (.Ok st) (operators_in (stack state) (specSrc source) state.pos.val) ⦄ := by
  have hm2 : (longest_symbol (code_symbols (stack state)) ((specSrc source).drop state.pos.val)).map
      (fun op => (op.2, op.1.length)) =
      some (if (specSrc source).getD (state.pos.val + 1) 0 = 61 then (.ColonEqual, 2) else (.Colon, 1)) := by
    rw [code_map _ _ _ (by rw [h58]; decide), h58]
    exact longest_symbol_58 _ _
  cases hl : longest_symbol (code_symbols (stack state)) ((specSrc source).drop state.pos.val) with
  | none =>
    rw [hl] at hm2
    cases hm2
  | some op =>
  obtain ⟨text, kind⟩ := op
  rw [hl] at hm2
  simp only [Option.map_some, Option.some.injEq] at hm2
  have hkind : kind = .Colon ∨ kind = .ColonEqual := by
    by_cases hB : (specSrc source).getD (state.pos.val + 1) 0 = 61 <;>
      simp only [hB, ↓reduceIte, Prod.mk.injEq] at hm2 <;> simp [hm2.1]
  unfold lex_colon
  step with field_context_eq state hs hcode as ⟨o, ho⟩
  cases o with
  | none =>
    step as ⟨i, hi⟩
    step with lexer.name.byte_at_getD as ⟨b, hb⟩
    step with with_equal_eq b .Colon .ColonEqual 1#usize (by simp) as ⟨kr, w, hp1, hp2⟩
    have hw2 : w.val ≤ 2 := by rw [hp2]; split <;> simp
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (emit_moves state kr i2 hs hroom)
    intro st hst
    have hbv : b.val = (specSrc source).getD (state.pos.val + 1) 0 := by rw [hb, hi]
    have hkr : kr = kind ∧ w.val = text.length := by
      rw [hbv] at hp1 hp2
      by_cases hB : (specSrc source).getD (state.pos.val + 1) 0 = 61 <;>
        simp only [hB, ↓reduceIte, Prod.mk.injEq] at hm2 hp1 hp2 <;>
        exact ⟨by rw [hp1, hm2.1], by rw [hp2, hm2.2]⟩
    obtain ⟨rfl, hw⟩ := hkr
    have hi2' : i2.val = state.pos.val + text.length := by rw [hi2, hw]
    rw [hi2'] at hst
    unfold operators_in
    rw [hl]
    rcases hkind with rfl | rfl
    all_goals
      dsimp only
      split
      · next rest heq =>
        obtain ⟨k, hk⟩ := ho _ (by rw [heq]; rfl)
        cases hk
      · exact hst
  | some c =>
    obtain ⟨ht, hpF, hd, hst⟩ := ho
    obtain ⟨cs, hL⟩ := live_cons state c ht
    step as ⟨i, hi⟩
    step with emit_eq state .Colon i hroom as ⟨st1, hE, g1, g2, g3, g4⟩
    simp only [interpolated_string.with_part, Std.bind_ok]
    apply WP.spec_mono (replace_top_eq st1 _ (by rw [g3, g4]; exact hs.2.2.1)
      (by rw [g4]; exact levels_pos state c cs hL))
    rintro st ⟨v, rfl, hv1, hv2⟩
    rw [hi] at hE
    unfold operators_in
    rw [hl]
    rcases hkind with rfl | rfl
    all_goals
      dsimp only
      rw [hst]
      dsimp only
      exact colon_field_moves state st1 c _ v hs ht hpF hd rfl hE g1 g2 g3 g4 hv1 hv2

theorem lex_exclamation_stack (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length)
    (hsize : source.length + 3 ≤ Usize.max) (h33 : (specSrc source).getD state.pos.val 0 = 33) :
    lex_exclamation source state ⦃ r =>
      Moves state (afterLex r) (operators_in (stack state) (specSrc source) state.pos.val) ⦄ := by
  have hdrop : (specSrc source).drop state.pos.val =
      33 :: (specSrc source).drop (state.pos.val + 1) := by
    rw [Proofs.Lexical.Strings.drop_getD_cons _ _ (by simp only [specSrc, List.length_map]; scalar_tac),
      h33]
  have hbang := bang_map (stack state) ((specSrc source).drop (state.pos.val + 1))
  rw [← hdrop, Spec.Lexical.drop_getD, Nat.add_zero] at hbang
  have hin : inside_fstring (stack state) = decide (0 < state.context_levels.val) := by
    rw [inside_fstring, open_strings_stack, Nat.min_eq_left hs.2.2.1]
  unfold lex_exclamation
  step as ⟨i, hi⟩
  step with lexer.name.byte_at_getD as ⟨b, hb⟩
  have hbv : (specSrc source).getD (state.pos.val + 1) 0 = b.val := by rw [hb, hi]
  rw [hbv] at hbang
  split
  · next h61 =>
    have hb61 : b.val = 61 := by rw [h61]; rfl
    simp only [hb61, ↓reduceIte] at hbang
    obtain ⟨text, hl, hn⟩ := symbol_of_map _ _ _ hbang
    step as ⟨i2, hi2⟩
    step with emit_moves state .NotEqual i2 hs hroom as ⟨st, hst⟩
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn, ← hi2]
    exact hst
  · next h61 =>
    have hb61 : b.val ≠ 61 := fun h => h61 (UScalar.eq_of_val_eq h)
    simp only [hb61, ↓reduceIte, hin] at hbang
    split
    · next hl0 =>
      have h0 : 0 < state.context_levels.val := by scalar_tac
      simp only [h0, decide_true, ↓reduceIte] at hbang
      obtain ⟨text, hl, hn⟩ := symbol_of_map _ _ _ hbang
      step with emit_moves state .Exclamation i hs hroom as ⟨st, hst⟩
      unfold operators_in
      rw [hl]
      dsimp only
      rw [hn, ← hi]
      exact hst
    · next hl0 =>
      have h0 : ¬ 0 < state.context_levels.val := by scalar_tac
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hbang
      have hl : longest_symbol (code_symbols (stack state)) ((specSrc source).drop state.pos.val) =
          none := by
        cases h : longest_symbol (code_symbols (stack state)) ((specSrc source).drop state.pos.val) with
        | none => rfl
        | some _ =>
          rw [h] at hbang
          cases hbang
      unfold operators_in
      rw [hl]
      simp only [WP.spec_ok]
      rfl

theorem lex_operator_stack (source : Slice U8) (state : Lexer compact) (hs : StackInv state)
    (hcode : text_mode (stack state) = none)
    (hroom : state.tokens.val.length < Usize.max) (hlt : state.pos.val < source.length)
    (hsize : source.length + 3 ≤ Usize.max) :
    lex_operator source state ⦃ r =>
      Moves state (afterLex r) (operators_in (stack state) (specSrc source) state.pos.val) ⦄ := by
  have hpos : state.pos.val < Usize.max := by scalar_tac
  unfold lex_operator
  step as ⟨x, hx⟩
  have hxv : (specSrc source).getD state.pos.val 0 = x.val := by
    have hlt' : state.pos.val < source.val.length := by scalar_tac
    rw [lexer.name.specSrc_getD source _ hlt, hx]
    simp [getElem!_pos, hlt']
  split
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 40 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_40
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact open_eq state .Lpar 41#u8 hs hcode (Or.inl ⟨rfl, rfl⟩) hroom hpos
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 91 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_91
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact open_eq state .Lsqb 93#u8 hs hcode (Or.inr (Or.inl ⟨rfl, rfl⟩)) hroom hpos
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 123 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_123
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact open_eq state .Lbrace 125#u8 hs hcode (Or.inr (Or.inr ⟨rfl, rfl⟩)) hroom hpos
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 41 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_41
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact closing_bracket_stack state .Rpar 41#u8 hs hcode (Or.inl ⟨rfl, rfl⟩) hroom hpos
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 93 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_93
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact closing_bracket_stack state .Rsqb 93#u8 hs hcode (Or.inr ⟨rfl, rfl⟩) hroom hpos
  · obtain ⟨text, hl, hn⟩ := symbol_at source (stack state) _ 125 (by rw [hxv]; rfl) (by decide) _ _
      longest_symbol_125
    unfold operators_in
    rw [hl]
    dsimp only
    rw [hn]
    exact closing_brace_stack state hs hcode hroom hpos
  · step with lex_colon_stack source state hs hcode hroom hlt hsize (by rw [hxv]; rfl) as ⟨l, hl⟩
    exact hl
  · exact lex_exclamation_stack source state hs hroom hlt hsize (by rw [hxv]; rfl)
  · rename_i n40 n91 n123 n41 n93 n125 n58 n33
    have ha : x.val ∉ ascii "()[]{}:!" := by
      rw [ascii_special]
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h
      · exact n40 (UScalar.eq_of_val_eq h)
      · exact n41 (UScalar.eq_of_val_eq h)
      · exact n91 (UScalar.eq_of_val_eq h)
      · exact n93 (UScalar.eq_of_val_eq h)
      · exact n123 (UScalar.eq_of_val_eq h)
      · exact n125 (UScalar.eq_of_val_eq h)
      · exact n58 (UScalar.eq_of_val_eq h)
      · exact n33 (UScalar.eq_of_val_eq h)
    have hx33 : x.val ≠ 33 := fun h => ha (by rw [ascii_special, h]; decide)
    step as ⟨i1, hi1⟩
    step with lexer.name.byte_at_getD as ⟨b, hb⟩
    step as ⟨i2, hi2⟩
    step with lexer.name.byte_at_getD as ⟨c, hc⟩
    step with operator_eq x b c ha as ⟨o, ho⟩
    have hsym := code_map (stack state) (specSrc source) state.pos.val (by rw [hxv]; exact hx33)
    rw [hxv, ← hi1, ← hb, ← hi2, ← hc] at hsym
    cases o with
    | none =>
      simp only [Option.map_none] at ho
      have hnone : longest_symbol OP_outside_fields [x.val, b.val, c.val] = none := by
        cases h : longest_symbol OP_outside_fields [x.val, b.val, c.val] with
        | none => rfl
        | some _ =>
          rw [h] at ho
          cases ho
      simp only [WP.spec_ok]
      unfold operators_in
      rw [hsym, hnone]
      rfl
    | some p =>
      obtain ⟨kind, width⟩ := p
      simp only [Option.map_some] at ho
      obtain ⟨text, hl, hn⟩ := symbol_of_map _ kind width.val ho.symm
      have hbf := other_kind _ _ _ ha text kind hl
      have hw3 : width.val = text.length := hn.symm
      have hwl : text.length ≤ 3 := by
        obtain ⟨hmem, _⟩ := longest_symbol_mem _ _ _ hl
        have hall : ∀ op ∈ OP_outside_fields, op.1.length ≤ 3 := by decide +kernel
        exact hall _ hmem
      step as ⟨i3, hi3⟩
      step with emit_moves state kind i3 hs hroom as ⟨st, hst⟩
      unfold operators_in
      rw [hsym, hl]
      dsimp only
      rw [hi3, hw3] at hst
      split
      all_goals first
        | (simp [bracketFirst] at hbf; done)
        | exact hst

end Proofs.Lexical.Stacks
