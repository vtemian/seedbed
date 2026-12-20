import Spec.TypeScript.Lexical.StringCharacterValid

namespace Spec.TypeScript

structure StringLiteral where
  span : Span
  quote : StringQuote
  characters : List StringUnit
  deriving DecidableEq, Repr

def StringLiteral.value (s : StringLiteral) : List Nat :=
  s.characters.flatMap StringUnit.units

def stringStart (src : Source) (pos : Nat) : Option (StringQuote × Nat) :=
  match matchBytes src pos [39] with
  | some start => some (.single, start)
  | none => (matchBytes src pos [34]).map (fun start => (.double, start))

def stringRun (src : Source) (pos : Nat) (quote : StringQuote) :
    Except Diagnostic (List StringUnit × Nat) :=
  match _h : stringCharacter src pos quote with
  | .error d => .error d
  | .ok none => .ok ([], pos)
  | .ok (some u) =>
    match stringRun src u.next quote with
    | .error d => .error d
    | .ok (us, stop) => .ok (u :: us, stop)
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh, _⟩ := stringCharacter_valid _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

abbrev StringLiteralResult := Except Diagnostic (Option StringLiteral)

def stringLiteral (src : Source) (pos : Nat) : StringLiteralResult :=
  match stringStart src pos with
  | none => .ok none
  | some (quote, start) =>
    match stringRun src start quote with
    | .error d => .error d
    | .ok (us, stop) => .ok (some ⟨⟨pos, stop + 1⟩, quote, us⟩)

inductive StringSteps (src : Source) (quote : StringQuote) : Nat → Nat → List StringUnit → Prop
  | nil {pos} : StringSteps src quote pos pos []
  | cons {pos stop u us} : stringCharacter src pos quote = .ok (some u) →
      StringSteps src quote u.next stop us → StringSteps src quote pos stop (u :: us)

variable {src : Source} {pos start : Nat} {quote : StringQuote}

theorem stringStart_some :
    stringStart src pos = some (quote, start) ↔
      matchBytes src pos [quote.byte] = some start := by
  cases quote <;> cases h : readByte src pos <;>
    simp [stringStart, matchBytes, h, StringQuote.byte] <;> split <;> simp_all <;> grind

theorem stringStart_none :
    stringStart src pos = none ↔ src[pos]? ≠ some 39 ∧ src[pos]? ≠ some 34 := by
  cases h : src[pos]? <;> simp [stringStart, matchBytes, readByte, h] <;> grind

theorem stringLiteral_none :
    stringLiteral src pos = .ok none ↔ src[pos]? ≠ some 39 ∧ src[pos]? ≠ some 34 := by
  rw [← stringStart_none]
  unfold stringLiteral
  grind

end Spec.TypeScript
