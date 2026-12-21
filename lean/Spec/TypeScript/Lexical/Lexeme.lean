import Spec.TypeScript.Lexical.NumericStart
import Spec.TypeScript.Lexical.PunctuatorSpans
import Spec.TypeScript.Lexical.RegexpLiteralValid
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Initial

theorem numberLead_iff {src : Source} {pos : Nat} {first : ByteStep}
    (hb : readByte src pos = some first) :
    numericLiteral src pos ≠ .ok none ↔ numberLead src first = true := by
  have hd : Radix.decimal.accepts = digit := by
    funext b
    grind [digit, Radix.accepts, hexDigit, Radix.base, Option.any]
  obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp [numericLiteral_none_iff, hd, he, numberLead]
  grind

theorem numberLexeme_valid {src : Source} {pos stop : Nat} {kind : TokenKind}
    (h : numberLexeme src pos = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold numberLexeme at h
  split at h <;> try contradiction
  next n hn =>
    cases h
    exact ⟨by split <;> decide, numericLiteral_progress hn⟩

theorem regexpLexeme_valid {src : Source} {pos stop : Nat} {kind : TokenKind}
    (h : regexpLexeme src pos = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold regexpLexeme at h
  split at h <;> try contradiction
  next r hr =>
    cases h
    obtain ⟨_, hb, hf, he⟩ := regexpLiteral_valid hr
    exact ⟨by decide, Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) hb) hf, he⟩

theorem symbol_valid {src : Source} {pos stop : Nat} {first : ByteStep} {goal : Goal} {mode : Mode}
    {kind : TokenKind} (hb : readByte src pos = some first)
    (h : symbol src pos first goal mode = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold symbol at h
  split at h
  · exact regexpLexeme_valid h
  split at h
  next hit he =>
    cases h
    have hc : contextualPunctuator src pos goal mode = some (kind, stop) := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa [contextualPunctuator, punctuator, hb] using he
    exact (contextualPunctuator_suffix hc).1.valid
  · contradiction

theorem lexeme_valid {src : Source} {start stop : Nat} {goal : Goal} {kind : TokenKind} {mode : Mode}
    {flags : TokenFlags} (hs : start ≤ src.length)
    (h : lexeme src start goal mode = .ok (kind, stop, flags)) :
    start ≤ stop ∧ stop ≤ src.length ∧
    (if kind = .eof then start = src.length ∧ stop = start else start < stop) := by
  unfold lexeme at h
  split at h
  · rename_i he
    have hh : src.length ≤ start := by simpa [readByte] using he
    cases h
    exact ⟨Nat.le_refl _, hs, by simp [Nat.le_antisymm hs hh]⟩
  · rename_i first hfirst
    have hvalid : kind ≠ .eof ∧ start < stop ∧ stop ≤ src.length := by
      split at h
      · exact nameLexeme_valid (readByte_progress hfirst).1 h
      split at h
      · exact stringLexeme_valid h
      split at h
      · exact templateLexeme_valid h
      unfold Except.map at h
      split at h
      · contradiction
      next pair he =>
        obtain ⟨_, _⟩ := pair
        cases h
        split at he
        · exact numberLexeme_valid he
        exact symbol_valid hfirst he
    rw [ite_eq_right hvalid.1]
    exact ⟨Nat.le_of_lt hvalid.2.1, hvalid.2.2, hvalid.2.1⟩

theorem goalLexeme_valid {src : Source} {pos start stop : Nat} {goal : Goal} {kind : TokenKind}
    {mode : Mode} {flags : TokenFlags} (hs : start ≤ src.length)
    (h : goalLexeme src pos start goal mode = .ok (kind, stop, flags)) :
    start ≤ stop ∧ stop ≤ src.length ∧
    (if kind = .eof then start = src.length ∧ stop = start else start < stop) := by
  unfold goalLexeme at h
  split at h
  · exact jsxChildLexeme_valid h
  split at h
  · split at h
    · contradiction
    next s he =>
      cases h
      obtain ⟨_, hl, hh⟩ := jsxAttributeString_valid he
      exact ⟨by grind, hh, by simp; grind⟩
    · exact lexeme_valid hs h
  · exact lexeme_valid hs h

theorem goalLexeme_end (src : Source) (goal : Goal) (mode : Mode) :
    goalLexeme src src.length src.length goal mode = .ok (.eof, src.length, .plain) := by
  have ha : jsxAttributeString src src.length = .ok none := jsxAttributeString_none.mpr (by simp)
  simp [goalLexeme, jsxChildLexeme_end, ha, lexeme, readByte]

end Spec.TypeScript.Initial
