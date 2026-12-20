import Spec.TypeScript.Lexical.Escape
import Spec.TypeScript.Token

namespace Spec.TypeScript

inductive Radix where
  | binary | octal | decimal | hex
  deriving DecidableEq, Repr

def Radix.base : Radix → Nat
  | .binary => 2
  | .octal => 8
  | .decimal => 10
  | .hex => 16

def Radix.accepts (radix : Radix) (b : Nat) : Bool :=
  (hexDigit b).any (· < radix.base)

theorem Radix.separator (radix : Radix) : radix.accepts 95 = false := by rfl

theorem Radix.ne_separator {radix : Radix} {b : Nat} (h : radix.accepts b = true) : b ≠ 95 := by
  rintro rfl
  simp [Radix.separator] at h

structure DigitRun where
  stop : Nat
  separated : Bool
  deriving DecidableEq, Repr

def digitTail (radix : Radix) (pos : Nat) (separated : Bool) : Source → Except Diagnostic DigitRun
  | [] => .ok ⟨pos, separated⟩
  | b :: bs =>
    if b = 95 then
      match bs with
      | [] => .error ⟨.numericSeparator, pos⟩
      | d :: ds =>
        if d = 95 then .error ⟨.consecutiveNumericSeparators, pos + 1⟩
        else if radix.accepts d then digitTail radix (pos + 2) true ds
        else .error ⟨.numericSeparator, pos⟩
    else if radix.accepts b then digitTail radix (pos + 1) separated bs
    else .ok ⟨pos, separated⟩

def digits (src : Source) (pos : Nat) (radix : Radix) : Except Diagnostic (Option DigitRun) :=
  match src.drop pos with
  | [] => .ok none
  | b :: bs =>
    if b = 95 then .error ⟨.numericSeparator, pos⟩
    else if radix.accepts b then (digitTail radix (pos + 1) false bs).map some
    else .ok none

inductive DigitSteps (radix : Radix) : Source → Prop where
  | nil : DigitSteps radix []
  | next {b bs} : radix.accepts b = true → DigitSteps radix bs → DigitSteps radix (b :: bs)
  | separated {b bs} :
    radix.accepts b = true → DigitSteps radix bs → DigitSteps radix (95 :: b :: bs)

inductive DigitSequence (radix : Radix) : Source → Prop where
  | first {b bs} :
    radix.accepts b = true → DigitSteps radix bs → DigitSequence radix (b :: bs)

def DigitBoundary (radix : Radix) : Source → Prop
  | [] => True
  | b :: _ => b ≠ 95 ∧ radix.accepts b = false

end Spec.TypeScript
