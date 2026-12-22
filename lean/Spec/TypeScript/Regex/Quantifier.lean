import Spec.TypeScript.Regex.Core

namespace Spec.TypeScript.Regex

private def infinity : Nat := 1 <<< 1024

private def roundedCount (n : Nat) : Nat :=
  let shift := n.log2 - 52
  let step : Nat := 1 <<< shift
  let high := n >>> shift
  let base := high <<< shift
  let twice := (n - base) * 2
  if twice > step || (twice == step && high % 2 == 1) then base + step else base

private def countValue (v : View) (start stop : Nat) : Nat :=
  roundedCount ((v.slice start stop).foldl (fun n c => min infinity (10 * n + (c - 48))) 0)

private def finishQuantifier (v : View) (pos stop : Nat) (available : Bool)
    (issues : List Issue) : Read Bool :=
  let next := if v.code stop == 63 then stop + 1 else stop
  let repeatIssue := if available then [] else [Issue.mk .repetition pos next]
  ⟨false, next, issues ++ repeatIssue⟩

def quantifier (ctx : Context) (pos : Nat) (available : Bool) : Read Bool :=
  let v := ctx.input
  let start := pos + 1
  if v.code pos != 123 then finishQuantifier v pos start available []
  else
    let lower := v.skip Initial.digit start
    let empty := lower == start
    if empty && !ctx.mode.wide then ⟨true, start, []⟩
    else
      let comma := v.code lower == 44
      let stop := if comma then v.skip Initial.digit (lower + 1) else lower
      let upper := decide (stop > lower + 1)
      let closed := v.code stop == 125
      if empty && !(comma && (upper || closed)) then
        ⟨true, stop, [⟨.unexpected, pos, start⟩]⟩
      else if !closed && !ctx.mode.wide then ⟨true, stop, []⟩
      else
        let issues := if empty then [Issue.mk .countMinimum start start]
          else if upper && countValue v start lower > countValue v (lower + 1) stop then
            [Issue.mk .countOrder start stop]
          else []
        let ending := v.expectCode 125 stop
        finishQuantifier v pos ending.next available (issues ++ ending.issues)

private def sample (s : String) (m : Mode := .unicode) (available : Bool := true) : Read Bool :=
  quantifier (.ascii s m) 0 available

example : sample "*?" = ⟨false, 2, []⟩ := by decide +kernel
example : sample "???" = ⟨false, 2, []⟩ := by decide +kernel
example : sample "+" .legacy false = ⟨false, 1, [⟨.repetition, 0, 1⟩]⟩ := by decide +kernel
example : sample "{3}" = ⟨false, 3, []⟩ := by decide +kernel
example : sample "{3,}?" = ⟨false, 5, []⟩ := by decide +kernel
example : sample "{,3}" .legacy = ⟨true, 1, []⟩ := by decide +kernel
example : sample "{,}" = ⟨false, 3, [⟨.countMinimum, 1, 1⟩]⟩ := by decide +kernel
example : sample "{,x" = ⟨true, 2, [⟨.unexpected, 0, 1⟩]⟩ := by decide +kernel
example : sample "{}" .sets = ⟨true, 1, [⟨.unexpected, 0, 1⟩]⟩ := by decide +kernel
example : sample "{3,2}" .legacy = ⟨false, 5, [⟨.countOrder, 1, 4⟩]⟩ := by decide +kernel
example : sample "{3,2x" .legacy = ⟨true, 4, []⟩ := by decide +kernel
example : sample "{3,2?" .sets false =
    ⟨false, 5, [⟨.countOrder, 1, 4⟩, .missing 4, ⟨.repetition, 0, 5⟩]⟩ := by decide +kernel
example : sample "{9007199254740993,9007199254740992}" = ⟨false, 35, []⟩ := by decide +kernel
example : roundedCount 9007199254740995 = 9007199254740996 := by decide +kernel
example : roundedCount (infinity - 2 ^ 970) = infinity := by decide +kernel
example : roundedCount (infinity - 2 ^ 970 - 1) = infinity - 2 ^ 971 := by decide +kernel

end Spec.TypeScript.Regex
