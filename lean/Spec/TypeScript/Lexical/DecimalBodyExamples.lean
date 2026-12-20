import Spec.TypeScript.Lexical.DecimalBody

namespace Spec.TypeScript

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : legacyInteger (ascii "0") 0 = none := by cbv
example : legacyInteger (ascii "10") 0 = none := by cbv
example : legacyInteger (ascii "0_1") 0 = none := by cbv
example : legacyInteger (ascii "x007_8") 1 = some ⟨4, true⟩ := by cbv
example : legacyInteger (ascii "0780.5") 0 = some ⟨4, false⟩ := by cbv
example : legacyInteger (ascii "009_1") 0 = some ⟨3, false⟩ := by cbv

example : decimalBody (ascii ".") 0 = .ok none := by cbv
example : decimalBody (ascii "x.e2") 1 = .ok none := by cbv
example : decimalBody (ascii "-1") 0 = .ok none := by cbv
example : decimalBody (ascii "+.5") 0 = .ok none := by cbv

example : decimalBody (ascii "0n") 0 = .ok (some ⟨1, false, false, none⟩) := by cbv
example : decimalBody (ascii "12_3abc") 0 = .ok (some ⟨4, true, false, none⟩) := by cbv
example : decimalBody (ascii ".5") 0 = .ok (some ⟨2, false, true, none⟩) := by cbv
example : decimalBody (ascii "1.") 0 = .ok (some ⟨2, false, true, none⟩) := by cbv
example : decimalBody (ascii "1.e2") 0 = .ok (some ⟨4, false, true, some .unsigned⟩) := by cbv
example : decimalBody (ascii "x0.1_2E+3") 1 = .ok (some ⟨9, true, true, some .plus⟩) := by cbv
example : decimalBody (ascii "1e-2_3n") 0 = .ok (some ⟨6, true, false, some .minus⟩) := by cbv
example : decimalBody (ascii ".5e-2x") 0 = .ok (some ⟨5, false, true, some .minus⟩) := by cbv

example : decimalBody (ascii "0_1") 0 = .error ⟨.numericSeparator, 1⟩ := by cbv
example : decimalBody (ascii "00") 0 = .error ⟨.legacyOctal, 0⟩ := by cbv
example : decimalBody (ascii "x077e+") 1 = .error ⟨.legacyOctal, 1⟩ := by cbv
example : decimalBody (ascii "07._") 0 = .error ⟨.legacyOctal, 0⟩ := by cbv
example : decimalBody (ascii "x08.5e2") 1 = .error ⟨.leadingZero, 1⟩ := by cbv
example : decimalBody (ascii "009") 0 = .error ⟨.leadingZero, 0⟩ := by cbv
example : decimalBody (ascii "08e+") 0 = .error ⟨.digitExpected, 4⟩ := by cbv
example : decimalBody (ascii "x09.1_") 1 = .error ⟨.numericSeparator, 5⟩ := by cbv

end Spec.TypeScript
