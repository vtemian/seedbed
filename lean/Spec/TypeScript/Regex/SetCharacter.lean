import Spec.TypeScript.Regex.Escape

namespace Spec.TypeScript.Regex

private def escapedPunctuation : List Nat :=
  [38, 45, 33, 35, 37, 44, 58, 59, 60, 61, 62, 64, 96, 126]

private def reservedDouble : List Nat :=
  [38, 33, 35, 37, 42, 43, 44, 46, 58, 59, 60, 61, 62, 63, 64, 96, 126]

def setCharacter (ctx : Context) (pos : Nat) : Read Nat :=
  let c := ctx.input.code pos
  let later := ctx.input.code (pos + 1)
  if c == beyond then ⟨beyond, pos, []⟩
  else if c == 92 then
    if escapedPunctuation.contains later then ⟨later, pos + 2, []⟩
    else characterEscape ctx pos false
  else if c == later && reservedDouble.contains c then
    ⟨beyond, pos + 2, [⟨.doublePunctuator, pos, pos + 2⟩]⟩
  else if [47, 40, 41, 91, 93, 123, 125, 45, 124].contains c then
    ⟨c, pos + 1, [⟨.unexpected, pos, pos + 1⟩]⟩
  else ctx.sourcePoint pos

private def stringContents (ctx : Context) (pos count : Nat) (strings : Bool) : Read Bool :=
  if _h : pos < ctx.input.size then
    let c := ctx.input.code pos
    if c == 125 then ⟨strings || count != 1, pos + 1, []⟩
    else if c == 124 then stringContents ctx (pos + 1) 0 (strings || count != 1)
    else
      let atom := setCharacter ctx pos
      let tail := stringContents ctx (max (pos + 1) atom.next) (count + 1) strings
      {tail with issues := atom.issues ++ tail.issues}
  else ⟨strings, pos, [.missing pos]⟩
termination_by ctx.input.size - pos
decreasing_by
  · exact Nat.sub_lt_sub_left _h (Nat.lt_succ_self _)
  · exact Nat.sub_lt_sub_left _h (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))

def stringDisjunction (ctx : Context) (pos : Nat) : Read Bool :=
  if ctx.input.code (pos + 2) == 123 then stringContents ctx (pos + 3) 0 false
  else ⟨false, pos + 2, [⟨.stringBrace, pos, pos + 2⟩]⟩

private def sample (s : String) : Read Nat := setCharacter (.ascii s .sets) 0

private def strings (s : String) : Read Bool := stringDisjunction (.ascii s .sets) 0

example : sample "" = ⟨beyond, 0, []⟩ := by decide +kernel
example : sample "\\b" = ⟨8, 2, []⟩ := by decide +kernel
example : sample "\\!" = ⟨33, 2, []⟩ := by decide +kernel
example : sample "\\-" = ⟨45, 2, []⟩ := by decide +kernel
example : sample "\\x61" = ⟨97, 4, []⟩ := by decide +kernel
example : sample "&&" = ⟨beyond, 2, [⟨.doublePunctuator, 0, 2⟩]⟩ := by decide +kernel
example : sample "\x2D\x2D" = ⟨45, 1, [⟨.unexpected, 0, 1⟩]⟩ := by decide +kernel
example : sample "*" = ⟨42, 1, []⟩ := by decide +kernel
example : strings "\\q" = ⟨false, 2, [⟨.stringBrace, 0, 2⟩]⟩ := by decide +kernel
example : strings "\\q{}" = ⟨true, 4, []⟩ := by decide +kernel
example : strings "\\q{a|b}" = ⟨false, 7, []⟩ := by decide +kernel
example : strings "\\q{a|}" = ⟨true, 6, []⟩ := by decide +kernel
example : strings "\\q{ab|c}" = ⟨true, 8, []⟩ := by decide +kernel
example : strings "\\q{\\||\\}}" = ⟨false, 9, []⟩ := by decide +kernel
example : strings "\\q{ab" = ⟨false, 5, [.missing 5]⟩ := by decide +kernel
example : strings "\\q{ab|z" = ⟨true, 7, [.missing 7]⟩ := by decide +kernel
example : strings "\\q{!!}" = ⟨false, 6, [⟨.doublePunctuator, 3, 5⟩]⟩ := by decide +kernel
example : stringDisjunction ⟨view [92, 113, 123, 240, 159, 141, 144, 125] 0 8, .sets, false⟩ 0 =
    ⟨false, 6, []⟩ := by decide +kernel

end Spec.TypeScript.Regex
