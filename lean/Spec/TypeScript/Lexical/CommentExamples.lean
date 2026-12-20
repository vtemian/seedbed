import Spec.TypeScript.Lexical.Comment

namespace Spec.TypeScript

example : singleLineComment [] 0 = none := by decide +kernel
example : singleLineComment [47] 0 = none := by decide +kernel
example : singleLineComment [47, 42] 0 = none := by decide +kernel
example : singleLineComment [47, 47] 0 = some ⟨.lineComment, ⟨0, 2⟩⟩ := by decide +kernel
example : singleLineComment [47, 47, 120, 13, 10] 0 =
    some ⟨.lineComment, ⟨0, 3⟩⟩ := by decide +kernel

private def nulAndSpaces : Source := [0, 0xC2, 0x85, 0xE2, 0x80, 0x8B]

example : singleLineComment ([120, 47, 47] ++ nulAndSpaces ++ [0xE2, 0x80, 0xA8, 120]) 1 =
    some ⟨.lineComment, ⟨1, 9⟩⟩ := by decide +kernel

example : multiLineComment [47, 47] 0 = .ok none := by with_unfolding_all rfl
example : multiLineComment [47, 120, 47] 0 = .ok none := by with_unfolding_all rfl
example : multiLineComment [47, 42, 42, 47] 4 = .ok none := by with_unfolding_all rfl
example : multiLineComment ([120, 47, 42] ++ nulAndSpaces ++ [42, 47, 10]) 1 =
    .ok (some ⟨.blockComment false, ⟨1, 11⟩⟩) := by with_unfolding_all rfl
example : multiLineComment [47, 42, 0xE2, 0x80, 0xA9, 42, 47] 0 =
    .ok (some ⟨.blockComment true, ⟨0, 7⟩⟩) := by with_unfolding_all rfl
example : multiLineComment [47, 42, 47, 42, 42, 47, 42, 47] 0 =
    .ok (some ⟨.blockComment false, ⟨0, 6⟩⟩) := by with_unfolding_all rfl
example : multiLineComment [47, 42, 47] 0 =
    .error ⟨.unterminatedComment, 3⟩ := by with_unfolding_all rfl
example : multiLineComment [120, 47, 42, 13, 10, 42] 1 =
    .error ⟨.unterminatedComment, 6⟩ := by with_unfolding_all rfl

end Spec.TypeScript
