import Spec.TypeScript.Lexical.JsxText

namespace Spec.TypeScript

private def probe (s : String) (pos : Nat := 0) := jsxText (Lexical.utf8_text s) pos

example : probe "<A>" 3 = .ok none := by cbv
example : probe "<A></A>" 3 = .ok none := by cbv
example : probe "{x}" = .ok none := by cbv
example : probe "<A> // </A>" 3 = .ok (some ⟨⟨3, 7⟩, false⟩) := by cbv
example : probe "<A>/*x*/{x}" 3 = .ok (some ⟨⟨3, 8⟩, false⟩) := by cbv
example : probe "&gt;&#125;{" = .ok (some ⟨⟨0, 10⟩, false⟩) := by cbv
example : jsxText [0, 92, 123] 0 = .ok (some ⟨⟨0, 2⟩, false⟩) := by cbv

example : probe " \t " = .ok (some ⟨⟨0, 3⟩, false⟩) := by cbv
example : probe " \r\n <" = .ok (some ⟨⟨0, 4⟩, true⟩) := by cbv
example : jsxText [0xC2, 0x85, 0xE2, 0x80, 0xA8, 32] 0 =
    .ok (some ⟨⟨0, 6⟩, true⟩) := by cbv
example : probe "\nx" = .ok (some ⟨⟨0, 2⟩, false⟩) := by cbv
example : probe "x\n" = .ok (some ⟨⟨0, 2⟩, true⟩) := by cbv
example : probe "π\n" = .ok (some ⟨⟨0, 3⟩, true⟩) := by cbv
example : probe "🍐\n" = .ok (some ⟨⟨0, 5⟩, false⟩) := by cbv
example : probe "<A>x\n" 3 = .ok (some ⟨⟨3, 5⟩, false⟩) := by cbv

private def marker : Source := [10, 60, 60, 60, 60, 60, 60, 60, 32, 120]

example : jsxText marker 1 = .ok none := by cbv
example : jsxText marker 0 = .error ⟨.conflictMarker, 1⟩ := by cbv
example : probe "<A>🍐>π}" 3 = .error ⟨.unexpectedJsxGreater, 7⟩ := by cbv
example : probe "<A>🍐}>" 3 = .error ⟨.unexpectedJsxRightBrace, 7⟩ := by cbv
example : jsxText [32] 2 = .error ⟨.invalidPosition, 2⟩ := by cbv
example : jsxText [32, 0xC2] 0 = .error ⟨.invalidUtf8, 1⟩ := by cbv
example : jsxText [0x80, 60] 0 = .error ⟨.invalidUtf8, 0⟩ := by cbv

end Spec.TypeScript
