import Spec.CSS.Run

namespace Spec.CSS

def asciiLower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

inductive Spelling (src : Source) : Nat → Nat → List Nat → Prop where
  | empty {p} : Spelling src p p []
  | more {p q s word} : runPoint src p .name = some s → Spelling src s.next q word →
      Spelling src p q (asciiLower s.value :: word)

def nameMatches (src : Source) (p stop : Nat) : List Nat → Bool
  | [] => p == stop
  | c :: word =>
    if p < stop then
      match runPoint src p .name with
      | none => false
      | some s => if asciiLower s.value = c then nameMatches src s.next stop word else false
    else false

example : nameMatches [85, 92, 55, 50, 32, 108, 40] 0 6 [117, 114, 108] := by decide +kernel
example : nameMatches [85, 92, 55, 50, 32, 108, 40] 0 4 [117, 114] = false := by decide +kernel
example : nameMatches [85, 82, 76, 115] 0 4 [117, 114, 108] = false := by decide +kernel
example : nameMatches [85, 92, 10, 76] 0 4 [117, 10, 108] = false := by decide +kernel

end Spec.CSS
