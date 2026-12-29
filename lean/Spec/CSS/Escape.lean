import Spec.CSS.Identifier

namespace Spec.CSS

def whitespace (c : Nat) : Bool := c == 9 || c == 10 || c == 32

def hexDigit (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

def hexTail (src : Source) (p value : Nat) : Nat → Scalar
  | 0 => ⟨value, p⟩
  | left + 1 =>
    let s := peek src p
    match hexDigit s.value with
    | none => ⟨value, p⟩
    | some digit => hexTail src s.next (value * 16 + digit) left

def escapeValue (c : Nat) : Nat :=
  if c ≠ 0 ∧ Spec.Lexical.scalar_value c then c else 0xFFFD

def readEscaped (src : Source) (p : Nat) : Scalar :=
  let first := peek src p
  match hexDigit first.value with
  | none => if first.value = 0 then ⟨0xFFFD, p⟩ else first
  | some d =>
    let raw := hexTail src first.next d 5
    let last := peek src raw.next
    ⟨escapeValue raw.value, if whitespace last.value then last.next else raw.next⟩

example : readEscaped [] 0 = ⟨0xFFFD, 0⟩ := by decide
example : readEscaped [41] 0 = ⟨41, 1⟩ := by decide
example : readEscaped [48, 32, 32] 0 = ⟨0xFFFD, 2⟩ := by decide
example : readEscaped [54, 49, 13, 10, 9] 0 = ⟨97, 4⟩ := by decide
example : readEscaped [48, 48, 48, 48, 54, 49, 98] 0 = ⟨97, 6⟩ := by decide
example : readEscaped [68, 56, 48, 48] 0 = ⟨0xFFFD, 4⟩ := by decide
example : readEscaped [70, 70, 70, 102, 102, 102, 12] 0 = ⟨0xFFFD, 7⟩ := by decide

end Spec.CSS
