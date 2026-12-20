import Spec.TypeScript.Lexical.LegacyEscape
import Spec.TypeScript.Lexical.LineContinuation
import Spec.TypeScript.Lexical.SimpleEscape
import Spec.TypeScript.Lexical.StringUnicode
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

def escapedCharacter (src : Source) (start : Nat) : StringUnitResult :=
  match sourceCharacter src start with
  | .error d => .error d
  | .eof => .error ⟨.unexpectedEndOfText, start⟩
  | .scalar value next =>
    match simpleEscape value with
    | some code => .ok (some ⟨some code, next, .simple⟩)
    | none => .ok (some ⟨some value, next, .identity⟩)

def escapeSequence (src : Source) (pos : Nat) : StringUnitResult :=
  match matchBytes src pos [92] with
  | none => .ok none
  | some start =>
    match lineContinuation src pos with
    | some stop => .ok (some ⟨none, stop, .continuation⟩)
    | none =>
      match legacyEscape src pos with
      | some e =>
        let kind := match e.kind with
          | .octal => DiagnosticKind.legacyOctalEscape
          | .nonOctalDecimal => DiagnosticKind.nonOctalDecimalEscape
        .error ⟨kind, pos⟩
      | none =>
        match hexEscape src pos with
        | .ok none =>
          match stringUnicodeEscape src pos with
          | .ok none => escapedCharacter src start
          | result => result
        | result => result

end Spec.TypeScript
