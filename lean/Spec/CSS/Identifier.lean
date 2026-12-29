import Spec.CSS.Input

namespace Spec.CSS

def peek (src : Source) (p : Nat) : Scalar :=
  (readScalar src p).getD ⟨0, p⟩

theorem peek_end {src : Source} {p : Nat} (h : src.length ≤ p) :
    peek src p = ⟨0, p⟩ := by
  rw [peek, readScalar_none.mpr h]
  rfl

def between (lo c hi : Nat) : Bool := lo ≤ c && c ≤ hi

def wideStart (c : Nat) : Bool :=
  c == 0xB7 || between 0xC0 c 0xD6 || between 0xD8 c 0xF6 ||
  between 0xF8 c 0x37D || between 0x37F c 0x1FFF || between 0x200C c 0x200D ||
  between 0x203F c 0x2040 || between 0x2070 c 0x218F || between 0x2C00 c 0x2FEF ||
  between 0x3001 c 0xD7FF || between 0xF900 c 0xFDCF ||
  between 0xFDF0 c 0xFFFD || between 0x10000 c 0x10FFFF

def nameStart (c : Nat) : Bool :=
  if c < 128 then c == 95 || between 65 c 90 || between 97 c 122
  else wideStart c

def validEscape (src : Source) (s : Scalar) : Bool :=
  s.value == 92 && (peek src s.next).value != 10

def initial (src : Source) (s : Scalar) : Bool :=
  nameStart s.value || validEscape src s

def startsIdentifier (src : Source) (p : Nat) : Bool :=
  let first := peek src p
  if first.value = 45 then
    let second := peek src first.next
    second.value == 45 || initial src second
  else initial src first

theorem startsIdentifier_live {src : Source} {p : Nat}
    (h : startsIdentifier src p = true) : p < src.length := by
  apply Nat.lt_of_not_ge
  intro he
  simp [startsIdentifier, peek_end he, initial, validEscape, nameStart, between] at h

example : startsIdentifier [45, 45, 62] 0 = true := by decide
example : startsIdentifier [45, 49] 0 = false := by decide
example : startsIdentifier [45, 92, 49] 0 = true := by decide
example : startsIdentifier [92] 0 = true := by decide
example : startsIdentifier [92, 13, 10] 0 = false := by decide
example : startsIdentifier [92, 12] 0 = false := by decide
example : startsIdentifier [0] 0 = true := by decide
example : startsIdentifier [0xC2, 0xA0] 0 = false := by decide
example : startsIdentifier [0xC2, 0xB7] 0 = true := by decide
example : startsIdentifier [0xC2] 0 = true := by decide

end Spec.CSS
