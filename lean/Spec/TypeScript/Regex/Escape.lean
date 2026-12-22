import Spec.TypeScript.Regex.Hex

namespace Spec.TypeScript.Regex

private def octal (v : View) (pos : Nat) (atom : Bool) : Read Nat :=
  let first := v.code (pos + 1)
  let second := v.code (pos + 2)
  let third := v.code (pos + 3)
  let isOctal := fun (n : Nat) => 48 ≤ n && n ≤ 55
  if first == 48 && !Initial.digit second then ⟨0, pos + 2, []⟩
  else
    let size := if !isOctal second then 1 else if first ≤ 51 && isOctal third then 3 else 2
    let next := pos + 1 + size
    let value := (v.slice (pos + 1) next).foldl (fun n d => n * 8 + (d - 48)) 0
    let fault := if atom || first == 48 then Fault.octalEscape else .classOctal
    ⟨value, next, [⟨fault, pos, next⟩]⟩

private def control (ctx : Context) (pos : Nat) (atom : Bool) : Read Nat :=
  let c := ctx.input.code (pos + 2)
  if (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) then ⟨c % 32, pos + 3, []⟩
  else if ctx.mode.wide then ⟨c, pos + 2, [⟨.controlEscape, pos, pos + 2⟩]⟩
  else if atom then ⟨92, pos + 1, []⟩
  else ⟨c, pos + 2, []⟩

private def escapedLiteral (c : Nat) : Option Nat :=
  match c with
  | 98 => some 8
  | 116 => some 9
  | 110 => some 10
  | 118 => some 11
  | 102 => some 12
  | 114 => some 13
  | _ =>
    if [39, 34, 94, 36, 47, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124].contains c then
      some c
    else none

def characterEscape (ctx : Context) (pos : Nat) (atom : Bool) : Read Nat :=
  let c := ctx.input.code (pos + 1)
  if c == 99 then control ctx pos atom
  else if c == 117 || c == 120 then hexEscape ctx pos
  else if 48 ≤ c && c ≤ 55 then octal ctx.input pos atom
  else if c == 56 || c == 57 then ⟨c, pos + 2, [⟨.classDecimal, pos, pos + 2⟩]⟩
  else if let some value := escapedLiteral c then ⟨value, pos + 2, []⟩
  else if ctx.mode.wide then ⟨c, pos + 2, [⟨.identityEscape, pos, pos + 2⟩]⟩
  else ⟨c, pos + 2, []⟩

private def sample (s : String) (atom : Bool := true) (mode : Mode := .unicode) : Read Nat :=
  characterEscape (.ascii s mode) 0 atom

example : sample "\\cZ" = ⟨26, 3, []⟩ := by decide +kernel
example : sample "\\c0" = ⟨48, 2, [⟨.controlEscape, 0, 2⟩]⟩ := by decide +kernel
example : sample "\\c0" true .legacy = ⟨92, 1, []⟩ := by decide +kernel
example : sample "\\c0" false .legacy = ⟨48, 2, []⟩ := by decide +kernel
example : sample "\\0" = ⟨0, 2, []⟩ := by decide +kernel
example : sample "\\07" = ⟨7, 3, [⟨.octalEscape, 0, 3⟩]⟩ := by decide +kernel
example : sample "\\400" false = ⟨32, 3, [⟨.classOctal, 0, 3⟩]⟩ := by decide +kernel
example : sample "\\377" false = ⟨255, 4, [⟨.classOctal, 0, 4⟩]⟩ := by decide +kernel
example : sample "\\8" false = ⟨56, 2, [⟨.classDecimal, 0, 2⟩]⟩ := by decide +kernel
example : sample "\\'" = ⟨39, 2, []⟩ := by decide +kernel
example : sample "\\!" = ⟨33, 2, [⟨.identityEscape, 0, 2⟩]⟩ := by decide +kernel

end Spec.TypeScript.Regex
