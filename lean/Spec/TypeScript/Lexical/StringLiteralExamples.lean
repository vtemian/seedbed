import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

private def ascii (s : String) : Source := s.toList.map Char.toNat

private def decoded (src : Source) (pos : Nat) :=
  (stringLiteral src pos).map (Option.map fun s => (s.span, s.quote, s.value))

example : stringLiteral (ascii "''") 0 = .ok (some ⟨⟨0, 2⟩, .single, []⟩) := by cbv
example : stringLiteral (ascii "x\"\";") 1 = .ok (some ⟨⟨1, 3⟩, .double, []⟩) := by cbv
example : stringLiteral (ascii "'a\\\r\nb'") 0 = .ok (some ⟨⟨0, 7⟩, .single,
    [⟨some 97, 2, .raw⟩, ⟨none, 5, .continuation⟩, ⟨some 98, 6, .raw⟩]⟩) := by cbv
example : decoded [39, 0, 34, 92, 39, 39, 0] 0 =
    .ok (some (⟨0, 6⟩, .single, [0, 34, 39])) := by cbv
example : decoded (ascii "x\"\\x41\\n\\q\"") 1 =
    .ok (some (⟨1, 11⟩, .double, [65, 10, 113])) := by cbv
example : decoded (ascii "'\\u0061b\\u{63}'") 0 =
    .ok (some (⟨0, 15⟩, .single, [97, 98, 99])) := by cbv
example : decoded [0, 34, 0xF0, 0x9F, 0x8D, 0x90, 34] 1 =
    .ok (some (⟨1, 7⟩, .double, [0xD83C, 0xDF50])) := by cbv
example : decoded (ascii "'\\u{1F350}'") 0 =
    .ok (some (⟨0, 11⟩, .single, [0xD83C, 0xDF50])) := by cbv
example : decoded (ascii "\"\\uD800\"") 0 =
    .ok (some (⟨0, 8⟩, .double, [0xD800])) := by cbv
example : decoded (ascii "x'\\u{DFFF}'") 1 =
    .ok (some (⟨1, 11⟩, .single, [0xDFFF])) := by cbv

example : stringLiteral [] 0 = .ok none := by cbv
example : stringLiteral [34] 2 = .ok none := by cbv
example : stringLiteral (ascii " 'x'") 0 = .ok none := by cbv
example : stringLiteral (ascii "`x`") 0 = .ok none := by cbv
example : stringLiteral (ascii "'x\"") 0 = .error ⟨.unterminatedString, 3⟩ := by cbv
example : stringLiteral [0, 34, 97, 13, 10, 34] 1 = .error ⟨.unterminatedString, 3⟩ := by cbv
example : stringLiteral [34, 0xED, 0xA0, 0x80, 34] 0 = .error ⟨.invalidUtf8, 1⟩ := by cbv
example : stringLiteral [39, 92] 0 = .error ⟨.unexpectedEndOfText, 2⟩ := by cbv
example : stringLiteral (ascii "'\\x0'") 0 = .error ⟨.hexDigitExpected, 4⟩ := by cbv
example : stringLiteral (ascii "'\\u{61'") 0 = .error ⟨.unterminatedUnicodeEscape, 6⟩ := by cbv
example : stringLiteral (ascii "'\\u{110000") 0 = .error ⟨.unicodeOutOfRange, 4⟩ := by cbv
example : stringLiteral (ascii "x'\\08\\9'") 1 = .error ⟨.legacyOctalEscape, 2⟩ := by cbv
example : stringLiteral (ascii "'a\\9'") 0 = .error ⟨.nonOctalDecimalEscape, 2⟩ := by cbv

end Spec.TypeScript
