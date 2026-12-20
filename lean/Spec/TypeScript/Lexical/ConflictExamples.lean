import Spec.TypeScript.Lexical.Conflict

namespace Spec.TypeScript

private def marker (byte : Nat) : Source := List.replicate 7 byte

example : [60, 62, 124, 61].all (fun b =>
    conflictMarker (marker b ++ [32, 120]) 0 == some 7 &&
    (conflictMarker (List.replicate 6 b ++ [32, 120]) 0).isNone &&
    (conflictMarker (marker b) 0).isNone) = true := by decide +kernel

example : [60, 62, 124].all (fun b =>
    [[b, 32], [9], [10], [0], [120], [0xC2, 0xA0]].all fun suffix =>
      (conflictMarker (marker b ++ suffix) 0).isNone) = true := by decide +kernel

example : [61, 9, 10, 0, 120].all (fun next =>
    conflictMarker (marker 61 ++ [next]) 0 == some 7) = true := by decide +kernel

example : conflictMarker [60, 60, 60, 61, 60, 60, 60, 32] 0 = none ∧
    conflictMarker [61, 61, 61, 61, 61, 61, 62, 32] 0 = none ∧
    conflictMarker (marker 45 ++ [32]) 0 = none := by decide +kernel

example : atLineStart [] 0 = true ∧ atLineStart [13, 10] 1 = true ∧
    atLineStart [13, 10] 2 = true ∧ atLineStart [13, 10] 3 = false := by decide +kernel

example : [[10], [13], [13, 10], [0xE2, 0x80, 0xA8], [0xE2, 0x80, 0xA9]].all (fun ending =>
    let before := 120 :: ending
    let src := before ++ marker 62 ++ [32]
    atLineStart src before.length &&
      conflictMarker src before.length == some (before.length + 7)) = true := by decide +kernel

example : [[120], [10, 32], [13, 9], [0xC2, 0x85], [0xEF, 0xBB, 0xBF], [0xE2, 0x80],
    [0xE2, 0x80, 0xAA]].all (fun before =>
    let src := before ++ marker 60 ++ [32]
    !atLineStart src before.length &&
      (conflictMarker src before.length).isNone) = true := by decide +kernel

end Spec.TypeScript
