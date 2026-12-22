import Spec.TypeScript.Regex.View
import Spec.TypeScript.Lexical.IdentifierClass

namespace Spec.TypeScript.Regex

inductive Fault where
  | expected | unexpected | countMinimum | countOrder | repetition | unknownFlag
  | duplicateFlag | conflictingFlags | toggleFlag | emptyModifiers | groupName | duplicateName
  | referenceSyntax | unknownName | unknownIndex | noCapture | controlEscape | identityEscape
  | octalEscape | classOctal | classDecimal | legacyUnicode | hexDigitExpected | unexpectedEnd
  | escapeScalar | escapeBrace | endpoint | reversedRange | stringComplement | mixedOperators
  | setOperand | stringAtom | stringBrace | doublePunctuator | nameMissing | nameInvalid
  | valueMissing | valueInvalid | loneMissing | stringProperty | loneInvalid | propertyMode
  | propertyBraces
  deriving DecidableEq, Repr

structure Issue where
  fault : Fault
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Issue.locate (v : View) (i : Issue) : Fault × Span :=
  (i.fault, v.range i.start i.stop)

def Issue.missing (pos : Nat) : Issue := ⟨.expected, pos, pos⟩

inductive Mode where
  | legacy | unicode | sets
  deriving DecidableEq, Repr

def Mode.wide (m : Mode) : Bool := m != .legacy

structure Context where
  input : View
  mode : Mode
  named : Bool
  deriving Repr

structure Read (α : Type) where
  value : α
  next : Nat
  issues : List Issue := []
  deriving DecidableEq, Repr

def View.skip (v : View) (accept : Nat → Bool) (pos : Nat) : Nat :=
  if _h : pos < v.size then
    if accept (v.code pos) then v.skip accept (pos + 1) else pos
  else pos
termination_by v.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.lt_succ_self _)

theorem View.skip_bounds (v : View) (accept : Nat → Bool) {pos : Nat} (h : pos ≤ v.size) :
    pos ≤ v.skip accept pos ∧ v.skip accept pos ≤ v.size := by
  rw [skip.eq_def]
  split
  next hp =>
    split
    · obtain ⟨lo, hi⟩ := v.skip_bounds accept (Nat.succ_le_of_lt hp)
      exact ⟨Nat.le_of_lt lo, hi⟩
    · exact ⟨Nat.le_refl _, h⟩
  · exact ⟨Nat.le_refl _, h⟩
termination_by v.size - pos
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (Nat.lt_succ_self _)

def View.expectCode (v : View) (code pos : Nat) : Read Unit :=
  if v.code pos == code then ⟨(), pos + 1, []⟩ else ⟨(), pos, [.missing pos]⟩

def Context.sourcePoint (ctx : Context) (pos : Nat) : Read Nat :=
  if ctx.mode.wide then ⟨ctx.input.point pos, pos + ctx.input.width pos, []⟩
  else ⟨ctx.input.code pos, pos + 1, []⟩

def Context.ascii (text : String) (mode : Mode := .legacy) (named : Bool := false) : Context :=
  let src := text.toList.map Char.toNat
  ⟨view src 0 src.length, mode, named⟩

example : (Context.ascii "xxy").input.skip (· == 120) 0 = 2 := by decide +kernel
example : (Context.ascii "xy").input.expectCode 121 1 = ⟨(), 2, []⟩ := by decide +kernel
example : (Context.ascii "x").input.expectCode 121 1 = ⟨(), 1, [.missing 1]⟩ := by decide +kernel

end Spec.TypeScript.Regex
