import Spec.CSS.Priority

namespace Spec.CSS

def hyphenEnd (src : Source) (p : Nat) : Option Nat :=
  match runPoint src p .name with
  | none => none
  | some s => if s.value = 45 then some s.next else none

def customPrefix (src : Source) (t : Token) : Bool :=
  match (hyphenEnd src t.start).bind (hyphenEnd src) with
  | none => false
  | some stop => decide (stop ≤ t.stop)

def kindAt (ts : List Token) (i : Nat) (k : Kind) : Bool :=
  match ts[i]? with
  | none => false
  | some t => t.kind == k

def declarationHead (src : Source) (ts : List Token) (i : Nat) : Option (Nat × Bool) :=
  let j := skipTrivia ts (i + 1)
  match ts[i]? with
  | none => none
  | some t =>
    if t.kind = .ident ∧ kindAt ts j .colon then some (j, customPrefix src t) else none

example : declarationHead [92, 50, 100, 32, 45, 120, 32, 58]
    [⟨.ident, 0, 6⟩, ⟨.whitespace, 6, 7⟩, ⟨.colon, 7, 8⟩] 0 = some (2, true) := by decide +kernel
example : customPrefix [45, 92, 50, 100, 32] ⟨.ident, 0, 4⟩ = false := by decide +kernel
example : declarationHead [120, 58] [⟨.ident, 0, 1⟩, ⟨.colon, 1, 2⟩] 0 =
    some (1, false) := by decide +kernel

end Spec.CSS
