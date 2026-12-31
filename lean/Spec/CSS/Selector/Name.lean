import Spec.CSS.Selector.Key

namespace Spec.CSS.Selector

def decode (src : Source) (p stop : Nat) : Option (List Nat) :=
  if _h : p < stop then
    match runPoint src p .name with
    | none => none
    | some s =>
      if _next : p < s.next then (decode src s.next stop).map (s.value :: ·) else none
  else if p = stop then some [] else none
termination_by stop - p
decreasing_by exact Nat.sub_lt_sub_left _h _next

def folded (src : Source) (p stop : Nat) : Option (List Nat) :=
  (decode src p stop).map (List.map asciiLower)

def pseudoRole (src : Source) (p stop : Nat) : Option Pseudo :=
  (folded src p stop).bind lookup

def nameKey (src : Source) (p stop key : Nat) : Nat :=
  ((folded src p stop).map (fun xs => xs.foldl extend key)).getD 0

example : decode [72, 92, 54, 49, 32, 83] 0 6 = some [72, 97, 83] := by decide +kernel
example : decode [72, 92, 54, 49, 32, 83] 0 4 = none := by decide +kernel
example : decode [65] 1 0 = none := by decide +kernel
example : decode [255] 0 1 = some [65533] := by decide +kernel
example : pseudoRole [58, 72, 92, 54, 49, 32, 83, 40] 1 7 = some .relational := by decide +kernel
example : pseudoRole [58, 72, 92, 54, 49, 32, 83, 40] 1 8 = none := by decide +kernel

end Spec.CSS.Selector
