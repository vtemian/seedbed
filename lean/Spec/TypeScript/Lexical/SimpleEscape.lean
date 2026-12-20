namespace Spec.TypeScript

def simpleEscape (b : Nat) : Option Nat :=
  match b with
  | 34 => some 34
  | 39 => some 39
  | 48 => some 0
  | 92 => some 92
  | 98 => some 8
  | 102 => some 12
  | 110 => some 10
  | 114 => some 13
  | 116 => some 9
  | 118 => some 11
  | _ => none

theorem simpleEscape_ascii {b value : Nat} (h : simpleEscape b = some value) :
    value < 128 := by
  unfold simpleEscape at h
  split at h <;> cases h <;> decide

example : "bfnrtv'\"\\0".toList.map (fun c => simpleEscape c.toNat) =
    [8, 12, 10, 13, 9, 11, 39, 34, 92, 0].map some := by decide

example : simpleEscape '8'.toNat = none := by decide
example : simpleEscape 'u'.toNat = none := by decide
example : simpleEscape 'x'.toNat = none := by decide

end Spec.TypeScript
