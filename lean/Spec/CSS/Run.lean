import Spec.CSS.Escape

namespace Spec.CSS

inductive Run where
  | name | digits | spaces
  deriving DecidableEq, Repr

def digit (c : Nat) : Bool := between 48 c 57

def nameCode (c : Nat) : Bool := c == 45 || digit c || nameStart c

def runPoint (src : Source) (p : Nat) (k : Run) : Option Scalar :=
  let s := peek src p
  match k with
  | .digits => if digit s.value then some s else none
  | .spaces => if whitespace s.value then some s else none
  | .name =>
    if nameCode s.value then some s
    else if validEscape src s then some (readEscaped src s.next)
    else none

def runEnd (src : Source) (p : Nat) (k : Run) : Nat :=
  match runPoint src p k with
  | none => p
  | some s =>
    if _h : p < s.next ∧ s.next ≤ src.length then runEnd src s.next k else p
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

inductive RunPrefix (src : Source) (k : Run) : Nat → Nat → Prop where
  | empty {p} : RunPrefix src k p p
  | more {p s q} : runPoint src p k = some s → RunPrefix src k s.next q → RunPrefix src k p q

example : runEnd [45, 49, 92, 58, 97, 92, 51, 50, 13, 10, 98, 46] 0 .name = 11 := by decide +kernel
example : runEnd [97, 0, 0xC3, 0xA9, 0xC2, 0xA0] 0 .name = 4 := by decide +kernel
example : runEnd [97, 92, 10] 0 .name = 1 := by decide +kernel
example : runEnd [97, 92] 0 .name = 2 := by decide +kernel
example : runEnd [48, 57, 46] 0 .digits = 2 := by decide +kernel
example : runEnd [13, 10, 32, 12, 9, 11] 0 .spaces = 5 := by decide +kernel

end Spec.CSS
