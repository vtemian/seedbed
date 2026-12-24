import Spec.TypeScript.Regex.SetCharacter
import Spec.TypeScript.Regex.Property

namespace Spec.TypeScript.Regex

structure Operand where
  character : Option Nat
  strings : Bool
  deriving DecidableEq, Repr

private def classValue (r : Read Bool) : Read Operand :=
  ⟨⟨none, r.value⟩, r.next, r.issues⟩

private def characterValue (r : Read Nat) : Read Operand :=
  ⟨⟨some r.value, false⟩, r.next, r.issues⟩

def setOperand (ctx : Context) (nested : Nat → Read Bool) (pos : Nat) : Read Operand :=
  let v := ctx.input
  let c := v.code pos
  if c == 91 then classValue (nested pos)
  else if c == 92 then
    match classEscape ctx pos with
    | some r => classValue r
    | none =>
      if v.code (pos + 1) == 113 then classValue (stringDisjunction ctx pos)
      else characterValue (setCharacter ctx pos)
  else characterValue (setCharacter ctx pos)

def classEnd (v : View) (pos : Nat) : Bool :=
  pos ≥ v.size || v.code pos == 93

def setOperator (v : View) (pos : Nat) : Bool :=
  let c := v.code pos
  (c == 45 || c == 38) && v.code (pos + 1) == c

def complementIssue (invert : Bool) (start : Nat) (r : Read Operand) : List Issue :=
  if invert && r.value.strings then [⟨.stringComplement, start, r.next⟩] else []

def setRange (ctx : Context) (nested : Nat → Read Bool) (invert : Bool)
    (start : Nat) (left : Read Operand) : Read Bool :=
  let second := left.next + 1
  let right := setOperand ctx nested second
  let lo := if left.value.character.isNone then [Issue.mk .endpoint start left.next] else []
  let bounds := match left.value.character, right.value.character with
    | _, none => [Issue.mk .endpoint second right.next]
    | some a, some b =>
      if a < beyond && b < a then [Issue.mk .reversedRange start right.next] else []
    | _, _ => []
  ⟨right.value.strings, right.next,
    lo ++ right.issues ++ complementIssue invert second right ++ bounds⟩

private def sample (s : String) : Read Operand :=
  setOperand (.ascii s .sets) (fun i => ⟨false, i + 2, []⟩) 0

example : sample "[]" = ⟨⟨none, false⟩, 2, []⟩ := by decide +kernel
example : sample "x" = ⟨⟨some 120, false⟩, 1, []⟩ := by decide +kernel
example : sample "\\s" = ⟨⟨none, false⟩, 2, []⟩ := by decide +kernel
example : sample "\\q{ab|cd}" = ⟨⟨none, true⟩, 9, []⟩ := by decide +kernel

end Spec.TypeScript.Regex
