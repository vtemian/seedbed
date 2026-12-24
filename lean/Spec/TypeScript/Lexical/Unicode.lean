import Spec.TypeScript.Lexical.UnicodeData

namespace Spec.TypeScript

def inRanges (code : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.any fun (first, last) => first ≤ code && code ≤ last

def validRanges (lo : Nat) (rs : List (Nat × Nat)) : Bool :=
  match rs with
  | [] => true
  | (first, last) :: rest =>
    lo ≤ first && first ≤ last && last < 0x110000 &&
      (last < 0xD800 || 0xE000 ≤ first) && validRanges (last + 2) rest

theorem idStartRanges_valid : validRanges 0 idStartRanges = true := by decide +kernel

theorem idContinueRanges_valid : validRanges 0 idContinueRanges = true := by decide +kernel

private def rangeSize (rs : List (Nat × Nat)) : Nat :=
  (rs.map fun (first, last) => last - first + 1).sum

example : unicodeVersion = "15.1.0" := by decide +kernel
example : idStartRanges.length = 660 ∧ rangeSize idStartRanges = 136967 := by decide +kernel
example : idContinueRanges.length = 769 ∧ rangeSize idContinueRanges = 140108 := by decide +kernel

example : validRanges 1 [(0, 1)] = false ∧ validRanges 0 [(4, 3)] = false ∧
    validRanges 0 [(1, 2), (2, 5)] = false ∧ validRanges 0 [(1, 2), (3, 5)] = false ∧
    validRanges 0 [(0xD7FF, 0xE000)] = false ∧
    validRanges 0 [(0x10FFFF, 0x110000)] = false := by decide +kernel

example : [0x309B, 0x2EBF0].all (fun c =>
    inRanges c idStartRanges && inRanges c idContinueRanges) = true := by decide +kernel

example : [0x5F, 0x301, 0x200C, 0x200D].all (fun c =>
    !inRanges c idStartRanges && inRanges c idContinueRanges) = true := by decide +kernel

example : [0x24, 0x1C89].all (fun c =>
    !inRanges c idStartRanges && !inRanges c idContinueRanges) = true := by decide +kernel

end Spec.TypeScript
