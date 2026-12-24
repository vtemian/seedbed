import Spec.TypeScript.Lexical.Ascii
import Spec.TypeScript.Lexical.Unicode

namespace Spec.TypeScript

def identifierStartCode (c : Nat) : Bool :=
  if c < 128 then Initial.nameStart c else inRanges c idStartRanges

def identifierPartCode (c : Nat) : Bool :=
  if c < 128 then Initial.namePart c else inRanges c idContinueRanges

private theorem ascii_codes : (List.range 128).all (fun c =>
    (Initial.nameStart c == (c == 36 || c == 95 || inRanges c idStartRanges)) &&
    (Initial.namePart c == (c == 36 || inRanges c idContinueRanges))) = true := by
  decide +kernel

theorem identifierStartCode_eq (c : Nat) :
    identifierStartCode c = (c == 36 || c == 95 || inRanges c idStartRanges) := by
  unfold identifierStartCode
  split
  next h =>
    have ha := List.all_eq_true.mp ascii_codes c (List.mem_range.mpr h)
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    exact ha.1
  next h =>
    have hn (a) (ha : a < 128) : c ≠ a := fun e => h (e.symm ▸ ha)
    simp [hn 36 (by decide), hn 95 (by decide)]

theorem identifierPartCode_eq (c : Nat) :
    identifierPartCode c = (c == 36 || inRanges c idContinueRanges) := by
  unfold identifierPartCode
  split
  next h =>
    have ha := List.all_eq_true.mp ascii_codes c (List.mem_range.mpr h)
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    exact ha.2
  next h =>
    have hn : c ≠ 36 := fun e => h (e.symm ▸ (by decide : 36 < 128))
    simp [hn]

example : [36, 65, 95, 122, 0x309B, 0x10400, 0x2EBF0].all
    (fun c => identifierStartCode c && identifierPartCode c) = true := by decide +kernel

example : [48, 0x301, 0x200C, 0x200D, 0x30FB, 0xFF65].all
    (fun c => !identifierStartCode c && identifierPartCode c) = true := by decide +kernel

example : [0, 35, 45, 58, 0x1C89, 0xD800, 0x110000].all
    (fun c => !identifierStartCode c && !identifierPartCode c) = true := by decide +kernel

end Spec.TypeScript
