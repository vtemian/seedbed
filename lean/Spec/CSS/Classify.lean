import Spec.CSS.Forest
import Spec.CSS.Head
import Spec.CSS.Links

namespace Spec.CSS

def firstBrace (ts : List Token) (ends : List Nat) (i : Nat) : Option Nat :=
  if itemEnd ts i then none
  else if kindAt ts i .openBrace then some i
  else if _h : i < ts.length ∧ i < componentEnd ends i then
    firstBrace ts ends (componentEnd ends i)
  else none
termination_by ts.length - i
decreasing_by exact Nat.sub_lt_sub_left _h.1 _h.2

def ordinaryValue (src : Source) (ts : List Token) (ends : List Nat) (start : Nat) : Bool :=
  let value := skipTrivia ts start
  match firstBrace ts ends value with
  | none => true
  | some i =>
    let tail := skipTrivia ts (componentEnd ends i)
    i == value && (itemEnd ts tail || important src ts tail)

def classify (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) (nested : Bool) : Branch :=
  if kindAt ts i .atKeyword then .atRule
  else match declarationHead src ts i with
    | none => .qualifiedRule
    | some (_, true) => if nested then .declaration else .invalid
    | some (colon, false) =>
      if nested && ordinaryValue src ts ends (colon + 1) then .declaration else .qualifiedRule

example : classify [98, 58, 120, 123, 125]
    [⟨.ident, 0, 1⟩, ⟨.colon, 1, 2⟩, ⟨.ident, 2, 3⟩, ⟨.openBrace, 3, 4⟩, ⟨.closeBrace, 4, 5⟩]
    [1, 2, 3, 5, 5] 0 true = .qualifiedRule := by decide +kernel

example : classify [120, 58, 123, 125]
    [⟨.ident, 0, 1⟩, ⟨.colon, 1, 2⟩, ⟨.openBrace, 2, 3⟩, ⟨.closeBrace, 3, 4⟩]
    [1, 2, 4, 4] 0 true = .declaration := by decide +kernel

end Spec.CSS
