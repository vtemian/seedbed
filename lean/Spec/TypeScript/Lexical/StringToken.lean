import Spec.TypeScript.Lexical.NameToken
import Spec.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.StringLiteralValid

namespace Spec.TypeScript.Initial

def stringLead (byte : Nat) : Bool := byte == 39 || byte == 34

def stringLexeme (src : Source) (pos : Nat) : FlaggedLexeme :=
  match stringLiteral src pos with
  | .error d => .error d
  | .ok none => .error ⟨.unexpectedByte, pos⟩
  | .ok (some s) => .ok (.stringLiteral, s.span.stop, ⟨s.flags.fixed, s.flags.braced⟩)

variable {src : Source} {pos stop : Nat} {kind : TokenKind} {flags : TokenFlags} {d : Diagnostic}

theorem stringLexeme_ok : stringLexeme src pos = .ok (kind, stop, flags) ↔
    ∃ s, stringLiteral src pos = .ok (some s) ∧ kind = .stringLiteral ∧
      stop = s.span.stop ∧ flags = ⟨s.flags.fixed, s.flags.braced⟩ := by
  unfold stringLexeme
  split <;> simp_all <;> simp [eq_comm]

theorem stringLexeme_valid (h : stringLexeme src pos = .ok (kind, stop, flags)) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  obtain ⟨s, hs, rfl, rfl, _⟩ := stringLexeme_ok.mp h
  obtain ⟨_, hl, hh, _⟩ := stringLiteral_valid hs
  exact ⟨by decide, by grind, hh⟩

theorem stringLexeme_error : stringLexeme src pos = .error d ↔
    stringLiteral src pos = .error d ∨
      stringLiteral src pos = .ok none ∧ d = ⟨.unexpectedByte, pos⟩ := by
  unfold stringLexeme
  split <;> simp_all <;> simp [eq_comm]

theorem stringLexeme_error_of_lead {first : ByteStep} (hb : readByte src pos = some first)
    (hl : stringLead first.value = true) :
    stringLexeme src pos = .error d ↔ stringLiteral src pos = .error d := by
  obtain ⟨b, hv, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [stringLexeme_error, stringLiteral_none, hv]
  simp [stringLead] at hl
  rcases hl with rfl | rfl <;> simp

example : stringLexeme [120, 39, 39, 59] 1 = .ok (.stringLiteral, 3, .plain) := by cbv
example : stringLexeme ("\"\\x41\"".toList.map Char.toNat) 0 =
    .ok (.stringLiteral, 6, .plain) := by cbv
example : stringLexeme ("'\\u0061b\\u{63}'".toList.map Char.toNat) 0 =
    .ok (.stringLiteral, 15, ⟨true, true⟩) := by cbv
example : stringLexeme [34, 92] 0 = .error ⟨.unexpectedEndOfText, 2⟩ := by cbv
example : stringLexeme [96] 0 = .error ⟨.unexpectedByte, 0⟩ := by cbv

end Spec.TypeScript.Initial
