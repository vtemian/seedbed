import Spec.TypeScript.Lexical.NumericStart
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Initial

theorem punctuation_ne_eof {b : Nat} {kind : TokenKind}
    (h : punctuation b = some kind) : kind ≠ .eof := by
  unfold punctuation at h
  split at h <;> cases h <;> decide

theorem numberOrDot_dot_iff {src : Source} {pos : Nat} {first : ByteStep}
    (hb : readByte src pos = some first) (hl : numberLead first.value = true) :
    numberOrDot src pos first.next = .ok (.dot, first.next) ↔
      first.value = 46 ∧ src[first.next]?.any Radix.decimal.accepts = false := by
  have hm : numberOrDot src pos first.next = .ok (.dot, first.next) ↔
      numericLiteral src pos = .ok none := by
    unfold numberOrDot
    split
    · simp_all
    · simp_all
    · split <;> simp_all
  rw [hm, numericLiteral_none_iff]
  obtain ⟨b, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  by_cases hd : b = 46
  · have hn : Radix.decimal.accepts 46 = false := rfl
    simp [he, hd, hn]
  · have hv : 48 ≤ b ∧ b ≤ 57 := by simpa [numberLead, digit, hd] using hl
    have hn : b - 48 < 10 := Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hv.2 48) (by decide)
    simp [he, hd, Radix.accepts, Radix.base, hexDigit, hv, hn]

theorem numberOrDot_valid {src : Source} {pos next stop : Nat} {kind : TokenKind}
    (hp : pos < next) (hb : next ≤ src.length)
    (h : numberOrDot src pos next = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold numberOrDot at h
  split at h
  · contradiction
  · cases h; exact ⟨by decide, hp, hb⟩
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

theorem oneByte_bound {src : Source} {pos b : Nat}
    (h : (matchBytes src pos [b]).isSome = true) : pos + 1 ≤ src.length := by
  obtain ⟨stop, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨rfl, hb⟩ := matchBytes_bounds hs
  exact hb (by simp)

theorem symbol_valid {src : Source} {pos stop : Nat} {first : ByteStep} {goal : Goal} {mode : Mode}
    {kind : TokenKind} (hp : pos < first.next) (hb : first.next ≤ src.length)
    (h : symbol src pos first goal mode = .ok (kind, stop)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  unfold symbol at h
  split at h
  · exact simpleRegex_valid hp hb h
  split at h
  · rename_i he
    cases h
    exact ⟨by decide, Nat.lt_succ_of_lt hp, oneByte_bound he.2⟩
  split at h
  · rename_i he
    cases h
    exact ⟨by decide, Nat.lt_succ_of_lt hp, oneByte_bound he.2.2⟩
  split at h
  · rename_i he
    cases h
    exact ⟨by decide, Nat.lt_succ_of_lt hp, oneByte_bound he.2.2.1⟩
  split at h
  · rename_i he
    cases h
    exact ⟨punctuation_ne_eof he, hp, hb⟩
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
    obtain ⟨hp, hb⟩ := readByte_progress hfirst
    have hvalid : kind ≠ .eof ∧ start < stop ∧ stop ≤ src.length := by
      split at h
      · exact nameLexeme_valid hp h
      split at h
      · exact stringLexeme_valid h
      unfold Except.map at h
      split at h
      · contradiction
      next pair he =>
        obtain ⟨_, _⟩ := pair
        cases h
        split at he
        · exact numberOrDot_valid hp hb he
        exact symbol_valid hp hb he
    rw [ite_eq_right hvalid.1]
    exact ⟨Nat.le_of_lt hvalid.2.1, hvalid.2.2, hvalid.2.1⟩

end Spec.TypeScript.Initial
