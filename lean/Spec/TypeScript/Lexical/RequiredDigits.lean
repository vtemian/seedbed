import Spec.TypeScript.Lexical.DigitRun

namespace Spec.TypeScript

def Radix.expected : Radix → DiagnosticKind
  | .decimal => .digitExpected
  | .binary => .binaryDigitExpected
  | .octal => .octalDigitExpected
  | .hex => .hexDigitExpected

def requiredDigits (src : Source) (pos : Nat) (radix : Radix) : Except Diagnostic DigitRun :=
  match digits src pos radix with
  | .ok (some run) => .ok run
  | .ok none => .error ⟨radix.expected, pos⟩
  | .error e => .error e

variable {src : Source} {pos : Nat} {radix : Radix} {run : DigitRun}

theorem requiredDigits_iff :
    requiredDigits src pos radix = .ok run ↔ digits src pos radix = .ok (some run) := by
  unfold requiredDigits
  split <;> simp_all

theorem requiredDigits_progress (h : requiredDigits src pos radix = .ok run) :
    pos < run.stop ∧ run.stop ≤ src.length :=
  digits_progress (requiredDigits_iff.mp h)

theorem requiredDigits_error {e : Diagnostic} :
    requiredDigits src pos radix = .error e ↔
      (DigitBoundary radix (src.drop pos) ∧ e = ⟨radix.expected, pos⟩) ∨
      digits src pos radix = .error e := by
  rw [← digits_none_iff, requiredDigits]
  split <;> simp_all
  exact eq_comm

end Spec.TypeScript
