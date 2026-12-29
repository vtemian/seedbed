import Spec.CSS.Token

namespace Spec.CSS

def isQuote (c : Nat) : Bool := c == 34 || c == 39

def stringNext (src : Source) (s : Scalar) : Nat :=
  if s.value = 92 then (readEscaped src s.next).next else s.next

def stringTail (src : Source) (p quote : Nat) : Kind × Nat :=
  let s := peek src p
  if s.value = 0 then (.string, p)
  else if s.value = quote then (.string, s.next)
  else if s.value = 10 then (.badString, p)
  else
    let q := stringNext src s
    if _h : p < q ∧ q ≤ src.length then stringTail src q quote else (.string, p)
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

def stringToken (src : Source) (p : Nat) : Option Token :=
  let s := peek src p
  if isQuote s.value then
    let out := stringTail src s.next s.value
    some ⟨out.1, p, out.2⟩
  else none

theorem stringTail_eof {src : Source} {p : Nat} (h : src.length ≤ p) (quote : Nat) :
    stringTail src p quote = (.string, p) := by
  rw [stringTail, peek_end h]
  rfl

theorem stringTail_newline {src : Source} {p quote : Nat}
    (h : (peek src p).value = 10) (hq : quote ≠ 10) :
    stringTail src p quote = (.badString, p) := by
  rw [stringTail]
  simp [h, Ne.symm hq]

example : stringToken [34, 39, 34, 10] 0 = some ⟨.string, 0, 3⟩ := by decide +kernel
example : stringToken [39, 13, 10] 0 = some ⟨.badString, 0, 1⟩ := by decide +kernel
example : stringToken [39, 92, 13, 10, 39] 0 = some ⟨.string, 0, 5⟩ := by decide +kernel
example : stringToken [34, 92] 0 = some ⟨.string, 0, 2⟩ := by decide +kernel

end Spec.CSS
