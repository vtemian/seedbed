import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

example : utf8Sequence [0] 0 = some (0, 1) := by decide +kernel
example : utf8Sequence [0x7F] 0 = some (0x7F, 1) := by decide +kernel
example : utf8Sequence [0xC2, 0x80] 0 = some (0x80, 2) := by decide +kernel
example : utf8Sequence [0xDF, 0xBF] 0 = some (0x7FF, 2) := by decide +kernel
example : utf8Sequence [0xE0, 0xA0, 0x80] 0 = some (0x800, 3) := by decide +kernel
example : utf8Sequence [0xED, 0x9F, 0xBF] 0 = some (0xD7FF, 3) := by decide +kernel
example : utf8Sequence [0xEE, 0x80, 0x80] 0 = some (0xE000, 3) := by decide +kernel
example : utf8Sequence [0xEF, 0xBF, 0xBF] 0 = some (0xFFFF, 3) := by decide +kernel
example : utf8Sequence [0xF0, 0x90, 0x80, 0x80] 0 = some (0x10000, 4) := by decide +kernel
example : utf8Sequence [0xF4, 0x8F, 0xBF, 0xBF] 0 = some (0x10FFFF, 4) := by decide +kernel

private def malformedUtf8 (src : Source) : Bool :=
  decide (utf8Sequence src 0 = none ∧ sourceCharacter src 0 = .error ⟨.invalidUtf8, 0⟩ ∧
    validateUtf8 src 0 = some ⟨.invalidUtf8, 0⟩)

example : [[0xC2], [0xE2, 0x82], [0xF0, 0x90, 0x80], [0x80], [0xC2, 0x7F],
    [0xE2, 0x82, 0xC0], [0xF0, 0x90, 0x80, 0], [0xC0, 0x80], [0xE0, 0x9F, 0xBF],
    [0xF0, 0x8F, 0xBF, 0xBF], [0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF],
    [0xF4, 0x90, 0x80, 0x80], [0xF5, 0x80, 0x80, 0x80], [256], [0xC2, 256]].all
    malformedUtf8 = true := by decide +kernel

example : sourceCharacter [0xEF, 0xBB, 0xBF, 0] 0 = .scalar 0xFEFF 3 := by decide +kernel
example : sourceCharacter [0xEF, 0xBB, 0xBF, 0] 3 = .scalar 0 4 := by decide +kernel
example : validateUtf8 [0xFF, 0xEF, 0xBB, 0xBF, 0, 0xF0, 0x90, 0x80, 0x80] 1 = none :=
  by decide +kernel

private def mixedUtf8 : Source := [0xFF, 0xC2, 0xA2, 0xE2, 0x82]

example : utf8Sequence mixedUtf8 1 = some (0xA2, 2) := by decide +kernel
example : sourceCharacter mixedUtf8 1 = .scalar 0xA2 3 := by decide +kernel
example : validateUtf8 mixedUtf8 0 = some ⟨.invalidUtf8, 0⟩ := by decide +kernel
example : validateUtf8 mixedUtf8 1 = some ⟨.invalidUtf8, 3⟩ := by decide +kernel
example : validateUtf8 mixedUtf8 2 = some ⟨.invalidUtf8, 2⟩ := by decide +kernel
example : sourceCharacter mixedUtf8 5 = .eof := by decide +kernel
example : validateUtf8 mixedUtf8 5 = none := by decide +kernel
example : sourceCharacter mixedUtf8 6 = .error ⟨.invalidPosition, 6⟩ := by decide +kernel
example : validateUtf8 mixedUtf8 6 = some ⟨.invalidPosition, 6⟩ := by decide +kernel

end Spec.TypeScript
