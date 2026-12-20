import Spec.TypeScript.Lexical.NumericLiteral

namespace Spec.TypeScript

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : numericLiteral (ascii "-1") 0 = .ok none := by cbv
example : numericLiteral (ascii ".") 0 = .ok none := by cbv
example : numericLiteral (ascii "x.5") 1 =
    .ok (some ⟨3, .decimal, false, true, none, false⟩) := by cbv
example : numericLiteral (ascii "1..x") 0 =
    .ok (some ⟨2, .decimal, false, true, none, false⟩) := by cbv
example : numericLiteral (ascii "1.e2") 0 =
    .ok (some ⟨4, .decimal, false, true, some .unsigned, false⟩) := by cbv
example : numericLiteral (ascii "1e-2_3") 0 =
    .ok (some ⟨6, .decimal, true, false, some .minus, false⟩) := by cbv
example : numericLiteral (ascii "1\\u006e") 0 =
    .ok (some ⟨1, .decimal, false, false, none, false⟩) := by cbv
example : numericLiteral (ascii "0b12") 0 =
    .ok (some ⟨3, .binary, false, false, none, false⟩) := by cbv
example : numericLiteral (ascii "0xAB_CDn") 0 =
    .ok (some ⟨8, .hex, true, false, none, true⟩) := by cbv

example : bigint (ascii "0n") 0 = .ok (some ⟨2, .decimal, false, false, none, true⟩) := by cbv
example : bigint (ascii "x1_2n;") 1 = .ok (some ⟨5, .decimal, true, false, none, true⟩) := by cbv
example : bigint (ascii "0B10n") 0 = .ok (some ⟨5, .binary, false, false, none, true⟩) := by cbv
example : bigint (ascii "0o7n") 0 = .ok (some ⟨4, .octal, false, false, none, true⟩) := by cbv
example : bigint (ascii "0x1na") 0 = .ok (some ⟨4, .hex, false, false, none, true⟩) := by cbv
example : bigint (ascii "123") 0 = .ok none := by cbv
example : bigint (ascii "0xa") 0 = .ok none := by cbv
example : bigint (ascii ".5") 0 = .ok none := by cbv
example : bigint (ascii "1e2n") 0 = .error ⟨.bigintExponent, 0⟩ := by cbv

example : numericLiteral (ascii "x1e2n") 1 = .error ⟨.bigintExponent, 1⟩ := by cbv
example : numericLiteral (ascii "1.0n") 0 = .error ⟨.bigintFraction, 0⟩ := by cbv
example : numericLiteral (ascii "1.e2n") 0 = .error ⟨.bigintFraction, 0⟩ := by cbv
example : numericLiteral (ascii "x1nn") 1 = .error ⟨.bigintFraction, 1⟩ := by cbv
example : numericLiteral (ascii "08.") 0 = .error ⟨.leadingZero, 0⟩ := by cbv
example : numericLiteral (ascii "0b2") 0 = .error ⟨.binaryDigitExpected, 2⟩ := by cbv
example : numericLiteral (ascii "0x") 0 = .error ⟨.identifierAfterNumber, 1⟩ := by cbv
example : numericLiteral (ascii "1N") 0 = .error ⟨.identifierAfterNumber, 1⟩ := by cbv
example : numericLiteral (ascii "x1na") 1 = .error ⟨.identifierAfterNumber, 3⟩ := by cbv
example : numericLiteral (ascii "1.0n\\u{61}") 0 = .error ⟨.identifierAfterNumber, 3⟩ := by cbv
example : numericLiteral (ascii "1a\\u{62") 0 = .error ⟨.unexpectedEndOfText, 7⟩ := by cbv
example : numericLiteral (ascii "1a\\u{62!") 0 = .error ⟨.unterminatedUnicodeEscape, 7⟩ := by cbv

end Spec.TypeScript
