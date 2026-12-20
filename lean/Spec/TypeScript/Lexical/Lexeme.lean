import Spec.TypeScript.Lexical.NumericStart
import Spec.TypeScript.Lexical.PunctuatorSpans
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

theorem simpleRegex_valid {src : Source} {pos body stop : Nat} {kind : TokenKind}
    (hp : pos < body) (hb : body ≤ src.length)
    (h : simpleRegex src pos body = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold simpleRegex at h
  dsimp only at h
  split at h
  · rename_i last hlast
    obtain ⟨hl, hh⟩ := readByte_progress hlast
    split at h
    · cases h
      have hbody : body < last.next := Nat.lt_of_le_of_lt (runEnd_bounds hb).1 hl
      exact ⟨by decide, Nat.lt_of_lt_of_le (Nat.lt_trans hp hbody) (runEnd_bounds hh).1,
        (runEnd_bounds hh).2⟩
    · split at h <;> contradiction
  · contradiction

theorem symbol_valid {src : Source} {pos stop : Nat} {first : ByteStep} {goal : Goal} {mode : Mode}
    {kind : TokenKind} (hb : readByte src pos = some first)
    (h : symbol src pos first goal mode = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold symbol at h
  split at h
  · exact simpleRegex_valid (readByte_progress hb).1 (readByte_progress hb).2 h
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

end Spec.TypeScript.Initial
