import Spec.TypeScript.Lexical.StringCharacter

namespace Spec.TypeScript

private def ascii (s : String) : Source := s.toList.map Char.toNat
private def ls : Source := [0xE2, 0x80, 0xA8]
private def ps : Source := [0xE2, 0x80, 0xA9]
private def pear : Source := [0xF0, 0x9F, 0x8D, 0x90]

example : escapeSequence [65] 0 = .ok none := by cbv
example : escapeSequence [] 1 = .ok none := by cbv
example : escapeSequence [92] 0 = .error ⟨.unexpectedEndOfText, 1⟩ := by cbv
example : escapeSequence [92, 0] 0 = .ok (some ⟨some 0, 2, .identity⟩) := by cbv
example : escapeSequence (92 :: pear) 0 = .ok (some ⟨some 0x1F350, 5, .identity⟩) := by cbv
example : escapeSequence (ascii "\\0") 0 = .ok (some ⟨some 0, 2, .simple⟩) := by cbv
example : escapeSequence (ascii "a\\08") 1 = .error ⟨.legacyOctalEscape, 1⟩ := by cbv
example : escapeSequence (ascii "\\377") 0 = .error ⟨.legacyOctalEscape, 0⟩ := by cbv
example : escapeSequence (ascii "\\8") 0 = .error ⟨.nonOctalDecimalEscape, 0⟩ := by cbv
example : escapeSequence (ascii "a\\x41") 1 = .ok (some ⟨some 65, 5, .hex⟩) := by cbv
example : escapeSequence (ascii "\\x1") 0 = .error ⟨.hexDigitExpected, 3⟩ := by cbv
example : escapeSequence [92, 13, 10] 0 = .ok (some ⟨none, 3, .continuation⟩) := by cbv
example : escapeSequence (92 :: ls) 0 = .ok (some ⟨none, 4, .continuation⟩) := by cbv
example : escapeSequence (92 :: ps) 0 = .ok (some ⟨none, 4, .continuation⟩) := by cbv
example : escapeSequence [92, 0xC2] 0 = .error ⟨.invalidUtf8, 1⟩ := by cbv

example : stringCharacter [39] 0 .single = .ok none := by cbv
example : stringCharacter [34] 0 .double = .ok none := by cbv
example : stringCharacter [34] 0 .single = .ok (some ⟨some 34, 1, .raw⟩) := by cbv
example : stringCharacter [39] 0 .double = .ok (some ⟨some 39, 1, .raw⟩) := by cbv
example : stringCharacter [92, 39] 0 .single = .ok (some ⟨some 39, 2, .simple⟩) := by cbv
example : stringCharacter [92, 34] 0 .double = .ok (some ⟨some 34, 2, .simple⟩) := by cbv
example : stringCharacter [0] 0 .double = .ok (some ⟨some 0, 1, .raw⟩) := by cbv
example : stringCharacter ls 0 .single = .ok (some ⟨some 0x2028, 3, .raw⟩) := by cbv
example : stringCharacter ps 0 .double = .ok (some ⟨some 0x2029, 3, .raw⟩) := by cbv
example : stringCharacter pear 0 .single = .ok (some ⟨some 0x1F350, 4, .raw⟩) := by cbv
example : stringCharacter [13, 10] 0 .double = .error ⟨.unterminatedString, 0⟩ := by cbv
example : stringCharacter [13, 10] 1 .single = .error ⟨.unterminatedString, 1⟩ := by cbv
example : stringCharacter [39] 1 .single = .error ⟨.unterminatedString, 1⟩ := by cbv
example : stringCharacter [39] 2 .single = .error ⟨.invalidPosition, 2⟩ := by cbv
example : stringCharacter [0xED, 0xA0, 0x80] 0 .double = .error ⟨.invalidUtf8, 0⟩ := by cbv
example : stringCharacter (ascii "\\uD800") 0 .double =
    .ok (some ⟨some 0xD800, 6, .fixed⟩) := by cbv
example : stringCharacter (ascii "\\u{DFFF}") 0 .single =
    .ok (some ⟨some 0xDFFF, 8, .braced⟩) := by cbv

end Spec.TypeScript
