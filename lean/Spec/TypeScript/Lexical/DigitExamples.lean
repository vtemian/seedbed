import Spec.TypeScript.Lexical.Digits

namespace Spec.TypeScript

private def ascii (text : String) : Source := text.toList.map Char.toNat

example : digits (ascii "0b10_12") 2 .binary = .ok (some ⟨6, true⟩) := by cbv
example : digits (ascii "0o078") 2 .octal = .ok (some ⟨4, false⟩) := by cbv
example : digits (ascii "x12_34_5.0") 1 .decimal = .ok (some ⟨8, true⟩) := by cbv
example : digits (ascii "0xAf_cDn") 2 .hex = .ok (some ⟨7, true⟩) := by cbv

example : digits (ascii "0b2") 2 .binary = .ok none := by cbv
example : digits (ascii "0o8") 2 .octal = .ok none := by cbv
example : digits (ascii "g") 0 .hex = .ok none := by cbv
example : digits (ascii "1") 1 .decimal = .ok none := by cbv
example : digits (ascii "1") 2 .decimal = .ok none := by cbv

example : digits (ascii "0x_1") 2 .hex =
    .error ⟨.numericSeparator, 2⟩ := by cbv
example : digits (ascii "1_") 0 .decimal =
    .error ⟨.numericSeparator, 1⟩ := by cbv
example : digits (ascii "0b1_2") 2 .binary =
    .error ⟨.numericSeparator, 3⟩ := by cbv
example : digits (ascii "0o7__1") 2 .octal =
    .error ⟨.consecutiveNumericSeparators, 4⟩ := by cbv
example : digits (ascii "1_2__3") 0 .decimal =
    .error ⟨.consecutiveNumericSeparators, 4⟩ := by cbv

end Spec.TypeScript
