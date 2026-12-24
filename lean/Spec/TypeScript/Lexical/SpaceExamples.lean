import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

example : whiteSpaceCodes.length = 23 ∧ whiteSpaceCodes.all (fun c =>
    let bs := Lexical.utf8 c
    let src := bs ++ [32]
    whiteSpace src 0 == some bs.length && (lineTerminator src 0).isNone &&
      spaceRun src 0 == bs.length + 1) = true := by decide +kernel

example : lineTerminatorCodes.length = 4 ∧ lineTerminatorCodes.all (fun (_, c) =>
    let bs := Lexical.utf8 c
    lineTerminator bs 0 == some bs.length && (whiteSpace bs 0).isNone &&
      spaceRun bs 0 == 0) = true := by decide +kernel

private def mixed : Source :=
  [0x61, 9, 0x85, 0x200B, 0xFEFF, 0x2028, 32].flatMap Lexical.utf8

example : whiteSpace mixed 2 = some 4 ∧ whiteSpace mixed 4 = some 7 ∧
    whiteSpace mixed 7 = some 10 ∧ spaceRun mixed 1 = 10 ∧
    lineTerminator mixed 10 = some 13 ∧ spaceRun mixed 13 = 14 := by decide +kernel

example : lineTerminator [13, 10] 0 = some 1 ∧ lineTerminator [13, 10] 1 = some 2 ∧
    lineTerminatorSequence [13, 10] 0 = some 2 := by decide +kernel

private def neither (src : Source) : Bool :=
  (whiteSpace src 0).isNone && (lineTerminator src 0).isNone && spaceRun src 0 == 0

example : [0, 8, 14, 0x84, 0x86, 0x180E, 0x1FFF, 0x200C, 0x200D, 0x202A, 0x2060, 0xFEFE].all
    (fun c => neither (Lexical.utf8 c)) = true := by decide +kernel

example : [[], [0xC2], [0xE2, 0x80], [0xEF, 0xBB], [0xC0, 0xA0]].all neither = true :=
  by decide +kernel
example : spaceRun [32, 0xE2, 0x80] 0 = 1 := by decide +kernel

example : spaceCursor mixed 1 = 10 ∧ spaceCursor mixed 13 = 14 ∧
    spaceCursor mixed 14 = 14 ∧ spaceCursor mixed 15 = 15 := by decide +kernel

example : spaceCursor [32, 0xE2, 0x80] 0 = 1 ∧
    spaceCursor (32 :: 97 :: List.replicate 4096 98) 0 = 1 := by decide +kernel

end Spec.TypeScript
