import Spec.TypeScript.Lexical.StringHex

namespace Spec.TypeScript

private def readHex (s : String) := hexEscape (s.toList.map Char.toNat)
private def readUnicode (s : String) := stringUnicodeEscape (s.toList.map Char.toNat)

example : readHex "\\x00" 0 = .ok (some ⟨some 0, 4, .hex⟩) := by cbv
example : readHex "ab\\xFf0" 2 = .ok (some ⟨some 255, 6, .hex⟩) := by cbv
example : readHex "\\u0061" 0 = .ok none := by cbv
example : readHex "\\X41" 0 = .ok none := by cbv
example : readHex "\\" 0 = .ok none := by cbv
example : readHex "\\x" 0 = .error ⟨.hexDigitExpected, 2⟩ := by cbv
example : readHex "a\\xF" 1 = .error ⟨.hexDigitExpected, 4⟩ := by cbv
example : readHex "\\x1_2" 0 = .error ⟨.hexDigitExpected, 3⟩ := by cbv
example : readHex "\\xg0" 0 = .error ⟨.hexDigitExpected, 2⟩ := by cbv

example : readUnicode "a\\u00610" 1 = .ok (some ⟨some 97, 7, .fixed⟩) := by cbv
example : readUnicode "\\uD800" 0 = .ok (some ⟨some 0xD800, 6, .fixed⟩) := by cbv
example : readUnicode "\\uFfFf" 0 = .ok (some ⟨some 65535, 6, .fixed⟩) := by cbv
example : readUnicode "\\x41" 0 = .ok none := by cbv
example : readUnicode "\\U0061" 0 = .ok none := by cbv
example : readUnicode "" 1 = .ok none := by cbv
example : readUnicode "\\u" 0 = .error ⟨.hexDigitExpected, 2⟩ := by cbv
example : readUnicode "x\\u123" 1 = .error ⟨.hexDigitExpected, 6⟩ := by cbv
example : readUnicode "\\u00g0" 0 = .error ⟨.hexDigitExpected, 4⟩ := by cbv

example : readUnicode "\\u{0}" 0 = .ok (some ⟨some 0, 5, .braced⟩) := by cbv
example : readUnicode "\\u{dfff}" 0 = .ok (some ⟨some 0xDFFF, 8, .braced⟩) := by cbv
example : readUnicode "x\\u{00010400}!" 1 = .ok (some ⟨some 0x10400, 13, .braced⟩) := by cbv
example : readUnicode "\\u{10Ffff}" 0 = .ok (some ⟨some 0x10FFFF, 10, .braced⟩) := by cbv
example : readUnicode "\\u{" 0 = .error ⟨.hexDigitExpected, 3⟩ := by cbv
example : readUnicode "\\u{}" 0 = .error ⟨.hexDigitExpected, 3⟩ := by cbv
example : readUnicode "x\\u{_}" 1 = .error ⟨.hexDigitExpected, 4⟩ := by cbv
example : readUnicode "\\u{41" 0 = .error ⟨.unexpectedEndOfText, 5⟩ := by cbv
example : readUnicode "x\\u{41z" 1 = .error ⟨.unterminatedUnicodeEscape, 6⟩ := by cbv
example : readUnicode "\\u{110000}" 0 = .error ⟨.unicodeOutOfRange, 3⟩ := by cbv
example : readUnicode "x\\u{00110000!" 1 = .error ⟨.unicodeOutOfRange, 4⟩ := by cbv
example : readUnicode "\\u{110000" 0 = .error ⟨.unicodeOutOfRange, 3⟩ := by cbv

end Spec.TypeScript
