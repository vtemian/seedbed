import Spec.TypeScript.Lexical.RequiredDigits

namespace Spec.TypeScript

def decimalInteger (src : Source) (pos : Nat) : Except Diagnostic (Option DigitRun) :=
  match readByte src pos with
  | none => .ok none
  | some first =>
    if first.value = 48 then
      if (matchBytes src first.next [95]).isSome then .error ⟨.numericSeparator, first.next⟩
      else .ok (some ⟨first.next, false⟩)
    else if Radix.decimal.accepts first.value then digits src pos .decimal
    else .ok none

def fraction (src : Source) (pos : Nat) : Except Diagnostic (Option DigitRun) :=
  match matchBytes src pos [46] with
  | none => .ok none
  | some start =>
    match digits src start .decimal with
    | .error d => .error d
    | .ok none => .ok (some ⟨start, false⟩)
    | .ok (some run) => .ok (some run)

inductive ExponentSign where
  | unsigned | plus | minus
  deriving DecidableEq, Repr

structure Exponent where
  stop : Nat
  separated : Bool
  sign : ExponentSign
  deriving DecidableEq, Repr

def exponentSign (src : Source) (pos : Nat) : ExponentSign × Nat :=
  match readByte src pos with
  | none => (.unsigned, pos)
  | some step =>
    if step.value = 43 then (.plus, step.next)
    else if step.value = 45 then (.minus, step.next)
    else (.unsigned, pos)

def exponent (src : Source) (pos : Nat) : Except Diagnostic (Option Exponent) :=
  match readByte src pos with
  | none => .ok none
  | some first =>
    if first.value = 69 ∨ first.value = 101 then
      let sign := exponentSign src first.next
      match requiredDigits src sign.2 .decimal with
      | .error d => .error d
      | .ok run => .ok (some ⟨run.stop, run.separated, sign.1⟩)
    else .ok none

variable {src : Source} {pos : Nat} {run : DigitRun}

theorem decimalInteger_progress (h : decimalInteger src pos = .ok (some run)) :
    pos < run.stop ∧ run.stop ≤ src.length := by
  unfold decimalInteger at h
  split at h
  · cases h
  next first he =>
    split at h
    · split at h <;> cases h
      exact readByte_progress he
    · split at h <;> first | exact digits_progress h | cases h

theorem fraction_progress (h : fraction src pos = .ok (some run)) :
    pos < run.stop ∧ run.stop ≤ src.length := by
  unfold fraction at h
  split at h
  · cases h
  next start hd =>
    obtain ⟨he, hb⟩ := matchBytes_bounds hd
    have hp : pos < start := by rw [he]; exact Nat.lt_succ_self _
    split at h
    · contradiction
    · cases h; exact ⟨hp, hb (by decide)⟩
    next r hr =>
      cases h
      obtain ⟨hl, hh⟩ := digits_progress hr
      exact ⟨Nat.lt_trans hp hl, hh⟩

private theorem exponentSign_le (src : Source) (pos : Nat) : pos ≤ (exponentSign src pos).2 := by
  unfold exponentSign
  split
  · exact Nat.le_refl _
  next step hs =>
    have hp := Nat.le_of_lt (readByte_progress hs).1
    split
    · exact hp
    · split <;> simp [hp]

theorem exponent_progress {result : Exponent} (h : exponent src pos = .ok (some result)) :
    pos < result.stop ∧ result.stop ≤ src.length := by
  unfold exponent at h
  split at h
  · cases h
  next first he =>
    split at h
    · dsimp only at h
      split at h
      · contradiction
      next run hr =>
        cases h
        obtain ⟨hl, hh⟩ := requiredDigits_progress hr
        exact ⟨Nat.lt_trans (readByte_progress he).1
          (Nat.lt_of_le_of_lt (exponentSign_le _ _) hl), hh⟩
    · cases h

end Spec.TypeScript
