import Spec.TypeScript.Lexical.ScalarBounds
import Spec.TypeScript.Lexical.StringCharacter

namespace Spec.TypeScript

variable {src : Source} {pos start : Nat} {u : StringUnit} {quote : StringQuote}

theorem escapeSequence_none :
    escapeSequence src pos = .ok none ↔ matchBytes src pos [92] = none := by
  unfold escapeSequence
  cases matchBytes src pos [92] with
  | none => simp
  | some start =>
    have : escapedCharacter src start ≠ .ok none := by unfold escapedCharacter; grind
    grind

theorem stringCharacter_none : stringCharacter src pos quote = .ok none ↔
    matchBytes src pos [quote.byte] = some (pos + 1) := by
  unfold stringCharacter rawStringCharacter
  cases hm : matchBytes src pos [quote.byte] with
  | none => grind
  | some stop =>
    have he : stop = pos + 1 := (matchBytes_bounds hm).1
    simp [he]

private theorem escapedCharacter_valid (hs : pos < start)
    (h : escapedCharacter src start = .ok (some u)) : u.ValidAt src.length pos := by
  unfold escapedCharacter at h
  split at h <;> try contradiction
  next v next hv =>
    obtain ⟨hl, hh, hb⟩ := sourceCharacter_bounds hv
    split at h
    next code he =>
      cases h
      exact StringUnit.valid_some (Nat.lt_trans hs hl) hh (by decide)
        (Nat.le_trans (Nat.le_of_lt (simpleEscape_ascii he)) (by decide))
    · cases h
      exact StringUnit.valid_some (Nat.lt_trans hs hl) hh (by decide) hb

theorem escapeSequence_valid (h : escapeSequence src pos = .ok (some u)) :
    u.ValidAt src.length pos := by
  unfold escapeSequence at h
  split at h
  · cases h
  next start hs =>
    have he : start = pos + 1 := (matchBytes_bounds hs).1
    split at h
    next stop ht =>
      cases h
      exact And.elim StringUnit.valid_continuation (lineContinuation_progress ht)
    · split at h
      · cases h
      · split at h
        · split at h
          · exact escapedCharacter_valid (he.symm ▸ Nat.lt_succ_self _) h
          · exact stringUnicodeEscape_valid h
        · exact (hexEscape_valid h).1

theorem stringCharacter_valid (h : stringCharacter src pos quote = .ok (some u)) :
    u.ValidAt src.length pos := by
  unfold stringCharacter at h
  split at h
  · cases h
  · split at h
    · unfold rawStringCharacter at h
      split at h <;> try contradiction
      next v next hv =>
        obtain ⟨hl, hh, hb⟩ := sourceCharacter_bounds hv
        split at h <;> cases h
        exact StringUnit.valid_some hl hh (by decide) hb
    · exact escapeSequence_valid h

end Spec.TypeScript
