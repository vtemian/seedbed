import Proofs.TypeScript.Source
import Spec.TypeScript.Token
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

def specSpan (span : text.Span) : Spec.TypeScript.Span :=
  ⟨span.start.val, span.stop.val⟩

def specTriviaKind : token.TriviaKind → Spec.TypeScript.TriviaKind
  | .Space => .space
  | .LineTerminator => .lineTerminator
  | .LineComment => .lineComment
  | .BlockComment hasLineBreak => .blockComment hasLineBreak
  | .Hashbang => .hashbang

def specTrivia (t : token.Trivia) : Spec.TypeScript.Trivia :=
  ⟨specTriviaKind t.kind, specSpan t.span⟩

def specLexError : error.LexError → Spec.TypeScript.Diagnostic
  | .InvalidPosition offset => ⟨.invalidPosition, offset.val⟩
  | .InvalidUtf8 offset => ⟨.invalidUtf8, offset.val⟩
  | .UnexpectedByte offset => ⟨.unexpectedByte, offset.val⟩
  | .UnterminatedComment offset => ⟨.unterminatedComment, offset.val⟩
  | .UnterminatedRegex offset => ⟨.unterminatedRegex, offset.val⟩
  | .LeadingZero offset => ⟨.leadingZero, offset.val⟩
  | .MisplacedHashbang offset => ⟨.misplacedHashbang, offset.val⟩
  | .ConflictMarker offset => ⟨.conflictMarker, offset.val⟩
  | .UnexpectedEndOfText offset => ⟨.unexpectedEndOfText, offset.val⟩
  | .UnterminatedUnicodeEscape offset => ⟨.unterminatedUnicodeEscape, offset.val⟩
  | .NumericSeparator offset => ⟨.numericSeparator, offset.val⟩
  | .ConsecutiveNumericSeparators offset => ⟨.consecutiveNumericSeparators, offset.val⟩
  | .DigitExpected offset => ⟨.digitExpected, offset.val⟩
  | .BinaryDigitExpected offset => ⟨.binaryDigitExpected, offset.val⟩
  | .OctalDigitExpected offset => ⟨.octalDigitExpected, offset.val⟩
  | .HexDigitExpected offset => ⟨.hexDigitExpected, offset.val⟩
  | .LegacyOctal offset => ⟨.legacyOctal, offset.val⟩
  | .IdentifierAfterNumber offset => ⟨.identifierAfterNumber, offset.val⟩
  | .BigintExponent offset => ⟨.bigintExponent, offset.val⟩
  | .BigintFraction offset => ⟨.bigintFraction, offset.val⟩
  | .UnterminatedString offset => ⟨.unterminatedString, offset.val⟩
  | .UnicodeOutOfRange offset => ⟨.unicodeOutOfRange, offset.val⟩
  | .LegacyOctalEscape offset => ⟨.legacyOctalEscape, offset.val⟩
  | .NonOctalDecimalEscape offset => ⟨.nonOctalDecimalEscape, offset.val⟩
  | .UnterminatedTemplate offset => ⟨.unterminatedTemplate, offset.val⟩
  | .UnexpectedJsxRightBrace offset => ⟨.unexpectedJsxRightBrace, offset.val⟩
  | .UnexpectedJsxGreater offset => ⟨.unexpectedJsxGreater, offset.val⟩
  | .NonTextFile => ⟨.nonTextFile, 0⟩

theorem specLexError_injective : Function.Injective specLexError := by
  intro a b
  cases a <;> cases b <;> simp [specLexError, UScalar.eq_equiv]

def specLex {α β : Type} (f : α → β) :
    core.result.Result α error.LexError → Except Spec.TypeScript.Diagnostic β
  | .Ok value => .ok (f value)
  | .Err err => .error (specLexError err)

@[step]
theorem scanner.trivia.piece_spec (kind : token.TriviaKind) (start stop : Usize) :
    scanner.trivia.piece kind start stop ⦃ r =>
      specTrivia r = ⟨specTriviaKind kind, ⟨start.val, stop.val⟩⟩ ⦄ := by
  unfold scanner.trivia.piece
  simp [specTrivia, specSpan]

end seedbed_typescript
