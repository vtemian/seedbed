import Spec.TypeScript.Lexical.RegexpClass
import Spec.TypeScript.Lexical.RegexpFlags

namespace Spec.TypeScript

private def bytes := Lexical.utf8_text

example : regexpEscape (bytes "/a") 0 1 = .ok none := by with_unfolding_all rfl
example : regexpEscape (bytes "/\\/") 0 1 = .ok (some 3) := by with_unfolding_all rfl
example : regexpEscape (bytes "/\\🍐a") 0 1 = .ok (some 6) := by with_unfolding_all rfl
example : regexpEscape (bytes "x /\\") 2 3 = .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpEscape [47, 92, 0xC2] 0 1 = .error ⟨.invalidUtf8, 2⟩ := by with_unfolding_all rfl
example : regexpEscape [47, 92, 0xE2, 0x80, 0xA8] 0 1 =
    .error ⟨.unterminatedRegex, 0⟩ := by with_unfolding_all rfl

example : regexpClass (bytes "/a") 0 1 = .ok none := by with_unfolding_all rfl
example : regexpClass (bytes "/[]/") 0 1 = .ok (some 3) := by with_unfolding_all rfl
example : regexpClass (bytes "/[/]/") 0 1 = .ok (some 4) := by with_unfolding_all rfl
example : regexpClass (bytes "/[\\]/]/") 0 1 = .ok (some 6) := by with_unfolding_all rfl
example : regexpClass (bytes "/[[a]/b]/v") 0 1 = .ok (some 5) := by with_unfolding_all rfl
example : regexpClass (bytes "x /[/") 2 3 = .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpClass (bytes "/[\\\r\n]") 0 1 = .error ⟨.unterminatedRegex, 0⟩ := by with_unfolding_all rfl

example : regexpFlags [] 0 = .ok 0 := by with_unfolding_all rfl
example : regexpFlags [] 1 = .error ⟨.invalidPosition, 1⟩ := by with_unfolding_all rfl
example : regexpFlags (bytes "/x/gguv") 3 = .ok 7 := by with_unfolding_all rfl
example : (regexpFlags (bytes "/x/𐐀π9_$🍐") 3).toOption = some 12 := by decide +kernel
example : regexpFlags (bytes "/x/g\\u0069") 3 = .ok 4 := by with_unfolding_all rfl
example : regexpFlags [103, 0xF5] 0 = .error ⟨.invalidUtf8, 1⟩ := by with_unfolding_all rfl

end Spec.TypeScript
