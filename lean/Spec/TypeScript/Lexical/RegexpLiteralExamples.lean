import Spec.TypeScript.Lexical.RegexpLiteral

namespace Spec.TypeScript

private def bytes := Lexical.utf8_text

example : regexpLiteral [] 0 = .ok none := by with_unfolding_all rfl
example : regexpLiteral (bytes "x/g") 0 = .ok none := by with_unfolding_all rfl
example : regexpLiteral (bytes "x//g") 1 = .ok none := by with_unfolding_all rfl
example : regexpLiteral (bytes "x/*g*/") 1 = .ok none := by with_unfolding_all rfl

example : regexpLiteral [47, 0, 47] 0 = .ok (some ⟨⟨0, 3⟩, 2⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "x=/=x/i;") 2 =
    .ok (some ⟨⟨2, 7⟩, 5⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/a\\/b/g;") 0 =
    .ok (some ⟨⟨0, 7⟩, 5⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/[/]/") 0 =
    .ok (some ⟨⟨0, 5⟩, 4⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/[\\]/]/") 0 =
    .ok (some ⟨⟨0, 7⟩, 6⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/[[a]/b]/v") 0 =
    .ok (some ⟨⟨0, 7⟩, 5⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/[[a]\x2D\x2D[b]]/v") 0 =
    .ok (some ⟨⟨0, 13⟩, 11⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/(/;") 0 =
    .ok (some ⟨⟨0, 3⟩, 2⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/a/gg;") 0 =
    .ok (some ⟨⟨0, 5⟩, 2⟩) := by with_unfolding_all rfl
example : regexpLiteral (bytes "/x/g\\u0069") 0 =
    .ok (some ⟨⟨0, 4⟩, 2⟩) := by with_unfolding_all rfl
example : (regexpLiteral (bytes "/x/𐐀π9_$🍐") 0).toOption =
    some (some ⟨⟨0, 12⟩, 2⟩) := by decide +kernel

example : regexpLiteral [47, 0x80, 47] 0 = .error ⟨.invalidUtf8, 1⟩ := by with_unfolding_all rfl
example : regexpLiteral [47, 97, 47, 0xF5] 0 = .error ⟨.invalidUtf8, 3⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "/") 0 = .error ⟨.unterminatedRegex, 0⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /[/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /a\\") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /\\\n/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /\\\r/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /\\\r\n/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /\\\u2028/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl
example : regexpLiteral (bytes "x /\\\u2029/") 2 =
    .error ⟨.unterminatedRegex, 2⟩ := by with_unfolding_all rfl

end Spec.TypeScript
