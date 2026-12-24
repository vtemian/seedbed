import Spec.TypeScript.Lexical.JsxMiss
import Spec.TypeScript.Lexical.NameToken

namespace Spec.TypeScript.Initial

def jsxChildLexeme (src : Source) (pos : Nat) : FlaggedLexeme :=
  match jsxDelimiter src pos with
  | some (kind, stop) => .ok (kind, stop, .plain)
  | none =>
    match jsxText src pos with
    | .error d => .error d
    | .ok none => .ok (.eof, pos, .plain)
    | .ok (some t) =>
      .ok (if t.allWhiteSpaces then .jsxTextAllWhiteSpaces else .jsxText, t.span.stop, .plain)

variable {src : Source} {pos stop : Nat} {kind : TokenKind} {flags : TokenFlags}

theorem jsxChildLexeme_end (src : Source) :
    jsxChildLexeme src src.length = .ok (.eof, src.length, .plain) := by
  have hd : jsxDelimiter src src.length = none := jsxDelimiter_none.mpr (by simp)
  simp [jsxChildLexeme, hd, jsxText_none.mpr (Or.inl rfl)]

theorem jsxChildLexeme_valid (h : jsxChildLexeme src pos = .ok (kind, stop, flags)) :
    pos ≤ stop ∧ stop ≤ src.length ∧
    (if kind = .eof then pos = src.length ∧ stop = pos else pos < stop) := by
  unfold jsxChildLexeme at h
  split at h
  next k last hd =>
    cases h
    obtain ⟨hn, hl, hh⟩ := jsxDelimiter_valid hd
    exact ⟨Nat.le_of_lt hl, hh, by simpa [hn] using hl⟩
  next hd =>
    split at h
    · contradiction
    next ht =>
      cases h
      have hp := (jsxText_none.mp ht).resolve_right (by simp [hd])
      simp [hp]
    next t ht =>
      cases h
      obtain ⟨_, hl, hh, _⟩ := jsxText_valid ht
      exact ⟨Nat.le_of_lt hl, hh, by split <;> simpa using hl⟩

theorem jsxChildLexeme_error {d : Diagnostic} :
    jsxChildLexeme src pos = .error d ↔ jsxText src pos = .error d := by
  unfold jsxChildLexeme
  split
  next k last hd => simp [jsxText, hd]
  · cases jsxText src pos with
    | error => simp
    | ok opt => cases opt <;> simp

end Spec.TypeScript.Initial
