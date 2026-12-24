import Spec.TypeScript.Lexical.Decimal
import Spec.TypeScript.Lexical.PrefixedInteger

namespace Spec.TypeScript

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : decimalInteger (ascii "x12_34.5") 1 = .ok (some ⟨6, true⟩) := by cbv
example : decimalInteger (ascii "089") 0 = .ok (some ⟨1, false⟩) := by cbv
example : decimalInteger (ascii "x0_1") 1 = .error ⟨.numericSeparator, 2⟩ := by cbv
example : decimalInteger (ascii ".5") 0 = .ok none := by cbv

example : fraction (ascii ".") 0 = .ok (some ⟨1, false⟩) := by cbv
example : fraction (ascii "12.3_4e5") 2 = .ok (some ⟨6, true⟩) := by cbv
example : fraction (ascii ".1_") 0 = .error ⟨.numericSeparator, 2⟩ := by cbv
example : fraction (ascii "5") 0 = .ok none := by cbv

example : exponent (ascii "1e2") 1 = .ok (some ⟨3, false, .unsigned⟩) := by cbv
example : exponent (ascii "E+1_2") 0 = .ok (some ⟨5, true, .plus⟩) := by cbv
example : exponent (ascii "1.2e-03;") 3 = .ok (some ⟨7, false, .minus⟩) := by cbv
example : exponent (ascii "e") 0 = .error ⟨.digitExpected, 1⟩ := by cbv
example : exponent (ascii "1E+x") 1 = .error ⟨.digitExpected, 3⟩ := by cbv
example : exponent (ascii "e1__2") 0 = .error ⟨.consecutiveNumericSeparators, 3⟩ := by cbv
example : exponent (ascii "+2") 0 = .ok none := by cbv

example : binaryInteger (ascii "x0B1_02") 1 = .ok (some ⟨6, true⟩) := by cbv
example : octalInteger (ascii "0o078") 0 = .ok (some ⟨4, false⟩) := by cbv
example : hexInteger (ascii "0Xa_Fn") 0 = .ok (some ⟨5, true⟩) := by cbv
example : binaryInteger (ascii "0b") 0 = .ok none := by cbv
example : octalInteger (ascii "x0O") 1 = .ok none := by cbv
example : hexInteger (ascii "0x") 0 = .ok none := by cbv
example : binaryInteger (ascii "0b2") 0 = .error ⟨.binaryDigitExpected, 2⟩ := by cbv
example : octalInteger (ascii "0O8") 0 = .error ⟨.octalDigitExpected, 2⟩ := by cbv
example : hexInteger (ascii "x0xg") 1 = .error ⟨.hexDigitExpected, 3⟩ := by cbv
example : hexInteger (ascii "0x_F") 0 = .error ⟨.numericSeparator, 2⟩ := by cbv

end Spec.TypeScript
