import Proofs.Lexical.MiddleText

namespace Proofs.Lexical.Middles

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings

def QuoteOk (m : Middle) : Prop := m.string.quote.char = 39 ∨ m.string.quote.char = 34

theorem quote_ne_zero (m : Middle) (hq : QuoteOk m) : m.string.quote.char ≠ 0 := by
  rcases hq with h | h <;> rw [h] <;> decide

theorem ne_quote (m : Middle) (hq : QuoteOk m) (b : Nat) (h1 : b ≠ 39) (h2 : b ≠ 34) :
    b ≠ m.string.quote.char := by
  rcases hq with h | h <;> rw [h] <;> assumption

theorem char_longest (p : Nat → Bool) (c : Nat) (v : List Nat) :
    (char p).longest (c :: v) = if p c then some 1 else none := by
  by_cases h : p c = true
  · rw [longest_cons_of_some _ c v 0 (by simp only [deriv, h, ↓reduceIte]; exact longest_empty v)]
    simp [h]
  · rw [longest_cons_of_none _ c v (by
      simp only [deriv, h, Bool.false_eq_true, ↓reduceIte]
      exact longest_of_dead _ accepts_nothing v)]
    simp [h, nullable]

theorem newline_crlf (v : List Nat) : newline.longest (13 :: 10 :: v) = some 2 := by
  rw [newline_eq, longest_alt, longest_seq_char_cons, longest_alt, char_longest, char_longest,
    char_longest]
  simp [is_cr, is_lf]

theorem newline_one (b : Nat) (v : List Nat) (hb : b = 10 ∨ (b = 13 ∧ v.getD 0 0 ≠ 10)) :
    newline.longest (b :: v) = some 1 := by
  rw [newline_eq, longest_alt, longest_seq_char_cons, longest_alt, char_longest, char_longest]
  rcases hb with rfl | ⟨rfl, hv⟩
  · simp [is_cr, is_lf]
  · rcases v with _ | ⟨c, v⟩
    · simp [is_cr, is_lf]
      rfl
    · simp only [List.getD_cons_zero] at hv
      simp [is_cr, is_lf, char_longest, hv]

theorem newline_none (b : Nat) (v : List Nat) (h10 : b ≠ 10) (h13 : b ≠ 13) :
    newline.longest (b :: v) = none := by
  rw [newline_eq, longest_alt, longest_seq_char_cons, longest_alt, char_longest, char_longest]
  simp [is_cr, is_lf, h10, h13]

theorem esc_other (b : Nat) (v : List Nat) (h : b ≠ 92) : stringescapeseq.longest (b :: v) = none := by
  rw [stringescapeseq_eq, longest_seq_char_cons]
  simp [is_backslash, h]

theorem esc_alone : stringescapeseq.longest [92] = none := by
  rw [stringescapeseq_eq, longest_seq_char_cons]
  simp [is_backslash, longest_nil, tail_nullable]

theorem tail_any (c : Nat) (v : List Nat) :
    tail.longest (c :: v) = some (max ((newline.longest (c :: v)).getD 0) 1) := by
  rw [tail, longest_alt, any_byte, char_longest]
  cases newline.longest (c :: v) <;> simp

theorem esc_two (c : Nat) (v : List Nat) (h : ¬(c = 13 ∧ v.getD 0 0 = 10)) :
    stringescapeseq.longest (92 :: c :: v) = some 2 := by
  rw [stringescapeseq_eq, longest_seq_char_cons, tail_any]
  by_cases h10 : c = 10
  · subst h10
    simp [is_backslash, newline_one 10 v (Or.inl rfl)]
  · by_cases h13 : c = 13
    · subst h13
      simp [is_backslash, newline_one 13 v (Or.inr ⟨rfl, fun e => h ⟨rfl, e⟩⟩)]
    · simp [is_backslash, newline_none c v h10 h13]

theorem esc_crlf (v : List Nat) : stringescapeseq.longest (92 :: 13 :: 10 :: v) = some 3 := by
  rw [stringescapeseq_eq, longest_seq_char_cons, tail_any, newline_crlf]
  simp [is_backslash]

theorem ends_other (m : Middle) (hq : QuoteOk m) (b : Nat) (v : List Nat)
    (h1 : b ≠ m.string.quote.char) (h123 : b ≠ 123) (h125 : b ≠ 125) :
    ends_middle m (b :: v) = false := by
  simp [ends_middle, opens_field, closes_field, quote_head _ (quote_ne_zero m hq) b v h1, starts_open,
    starts_close, h123, h125]

theorem newline_text (m : Middle) (hq : QuoteOk m) (htr : m.string.quote.triple = true)
    (named : Bool) (b : Nat) (v : List Nat) (k : Nat) (hb : b = 10 ∨ b = 13)
    (hk : newline.longest (b :: v) = some k) :
    text_from m named (b :: v) = text_from m named ((b :: v).drop k) + k := by
  have h92 : b ≠ 92 := by rcases hb with rfl | rfl <;> decide
  have h123 : b ≠ 123 := by rcases hb with rfl | rfl <;> decide
  have h125 : b ≠ 125 := by rcases hb with rfl | rfl <;> decide
  have hlb : line_end b = true := by rcases hb with rfl | rfl <;> rfl
  have e3 : FSTRING_MIDDLE m (b :: v) = some k := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, doubled_brace, middle_newline, named_escape,
      starts_esc_open, starts_esc_close, starts_esc_named, starts_open2, starts_close2, hlb, h92, h123,
      h125, esc_other b v h92, htr, hk]
  rw [text_step m named _ k (by simp [starts_close, h125])
    (ends_other m hq b v (ne_quote m hq b (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide)) h123 h125) e3]
  simp [named_escape, doubled_brace, starts_esc_named, starts_open2, starts_close2, beq_f h92, h123,
    h125]

theorem esc_brace_text (m : Middle) (hq : QuoteOk m) (named : Bool) (c : Nat) (v : List Nat)
    (hc : c = 123 ∨ c = 125) :
    text_from m named (92 :: c :: v) = text_from m named (c :: v) + 1 := by
  have e3 : FSTRING_MIDDLE m (92 :: c :: v) = some 1 := by
    rcases hc with rfl | rfl <;> simp [FSTRING_MIDDLE, middle_character, middle_escape, is_backslash,
      starts_esc_open, starts_esc_close]
  rw [text_step m named _ 1 (by simp [starts_close])
    (ends_other m hq 92 _ (ne_quote m hq 92 (by decide) (by decide)) (by decide) (by decide)) e3]
  rcases hc with rfl | rfl <;> simp [named_escape, doubled_brace, starts_esc_named, starts_open2,
    starts_close2]

theorem esc_named_text (m : Middle) (hq : QuoteOk m) (hr : m.string.raw = false) (named : Bool)
    (v : List Nat) (hv : v.getD 0 0 = 123) :
    text_from m named (92 :: 78 :: v) = text_from m true (v.drop 1) + 3 := by
  rw [List.getD_eq_getElem?_getD] at hv
  have hn : named_escape m (92 :: 78 :: v) = true := by
    simp [named_escape, starts_esc_named, hv, hr]
  have e3 : FSTRING_MIDDLE m (92 :: 78 :: v) = some 3 := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, is_backslash, starts_esc_open,
      starts_esc_close, hn]
  rw [text_step m named _ 3 (by simp [starts_close])
    (ends_other m hq 92 _ (ne_quote m hq 92 (by decide) (by decide)) (by decide) (by decide)) e3, hn]
  simp

theorem esc_char_text (m : Middle) (hq : QuoteOk m) (named : Bool) (c : Nat) (v : List Nat) (k : Nat)
    (h123 : c ≠ 123) (h125 : c ≠ 125) (hN : ¬(m.string.raw = false ∧ c = 78 ∧ v.getD 0 0 = 123))
    (hk : stringescapeseq.longest (92 :: c :: v) = some k) :
    text_from m named (92 :: c :: v) = text_from m named ((92 :: c :: v).drop k) + k := by
  have hn : named_escape m (92 :: c :: v) = false := by
    simp only [named_escape, starts_esc_named, List.getD_cons_zero, List.getD_cons_succ]
    cases hr : m.string.raw
    · by_cases h78 : c = 78
      · have : v.getD 0 0 ≠ 123 := fun e => hN ⟨hr, h78, e⟩
        rw [List.getD_eq_getElem?_getD] at this
        simp [h78, this]
      · simp [h78]
    · simp
  have e3 : FSTRING_MIDDLE m (92 :: c :: v) = some k := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, is_backslash, starts_esc_open,
      starts_esc_close, hn, hk, h123, h125]
  rw [text_step m named _ k (by simp [starts_close])
    (ends_other m hq 92 _ (ne_quote m hq 92 (by decide) (by decide)) (by decide) (by decide)) e3, hn]
  simp [doubled_brace, starts_open2, starts_close2]

theorem open_doubled_text (m : Middle) (hq : QuoteOk m) (hf : m.in_format_spec = false) (named : Bool)
    (v : List Nat) (hv : v.getD 0 0 = 123) :
    text_from m named (123 :: v) = text_from m false (v.drop 1) + 2 := by
  rw [List.getD_eq_getElem?_getD] at hv
  have hd : doubled_brace m (123 :: v) = some 2 := by
    simp [doubled_brace, starts_open2, hv, hf]
  have e2 : ends_middle m (123 :: v) = false := by
    simp [ends_middle, opens_field, closes_field, quote_head _ (quote_ne_zero m hq) 123 v
      (ne_quote m hq 123 (by decide) (by decide)), starts_open, starts_open2, starts_close, hv, hf]
  have e3 : FSTRING_MIDDLE m (123 :: v) = some 2 := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, is_open, esc_other 123 v (by decide),
      starts_esc_open, starts_esc_close, starts_esc_named, named_escape, hd]
  rw [text_step m named _ 2 (by simp [starts_close]) e2 e3, hd]
  simp [named_escape, starts_esc_named]

theorem close_doubled_text (m : Middle) (hq : QuoteOk m) (hf : m.in_field = false) (v : List Nat)
    (hv : v.getD 0 0 = 125) :
    text_from m false (125 :: v) = text_from m false (v.drop 1) + 2 := by
  rw [List.getD_eq_getElem?_getD] at hv
  have hd : doubled_brace m (125 :: v) = some 2 := by
    simp [doubled_brace, starts_open2, starts_close2, hv, hf]
  have e2 : ends_middle m (125 :: v) = false := by
    simp [ends_middle, opens_field, closes_field, quote_head _ (quote_ne_zero m hq) 125 v
      (ne_quote m hq 125 (by decide) (by decide)), starts_open, starts_close, hf]
  have e3 : FSTRING_MIDDLE m (125 :: v) = some 2 := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, is_open, is_close,
      esc_other 125 v (by decide), starts_esc_open, starts_esc_close, starts_esc_named, named_escape, hd]
  rw [text_step m false _ 2 (by simp) e2 e3, hd]
  simp [named_escape, starts_esc_named]

end Proofs.Lexical.Middles
