import Spec.TypeScript.Regex.Escape
import Spec.TypeScript.Regex.Property

namespace Spec.TypeScript.Regex

private def classAtom (ctx : Context) (pos : Nat) : Read (Option Nat) :=
  let v := ctx.input
  if v.code pos != 92 then
    let c := ctx.sourcePoint pos
    ⟨some c.value, c.next, []⟩
  else if pos + 1 ≥ v.size then ⟨some 92, pos + 1, [⟨.unexpectedEnd, pos, pos + 1⟩]⟩
  else if v.code (pos + 1) == 45 then ⟨some 45, pos + 2, []⟩
  else if let some c := classEscape ctx pos then ⟨none, c.next, c.issues⟩
  else
    let c := characterEscape ctx pos false
    ⟨some c.value, c.next, c.issues⟩

private def classExit (v : View) (pos : Nat) : Bool :=
  pos ≥ v.size || v.code pos == 93

private def endpointIssues (ctx : Context) (pos : Nat) (a : Read (Option Nat)) : List Issue :=
  if ctx.mode.wide && a.value.isNone then a.issues ++ [⟨.endpoint, pos, a.next⟩]
  else a.issues

private def rangeItem (ctx : Context) (pos : Nat) : Read Unit :=
  let lo := classAtom ctx pos
  if ctx.input.code lo.next != 45 then ⟨(), lo.next, lo.issues⟩
  else if classExit ctx.input (lo.next + 1) then ⟨(), lo.next + 1, lo.issues⟩
  else
    let hi := classAtom ctx (lo.next + 1)
    let issues := endpointIssues ctx pos lo ++ endpointIssues ctx (lo.next + 1) hi
    let order := match lo.value, hi.value with
      | some a, some b =>
        if a < beyond && b < a then [Issue.mk .reversedRange pos hi.next] else []
      | _, _ => []
    ⟨(), hi.next, issues ++ order⟩

private def ranges (ctx : Context) (pos : Nat) : Read Unit :=
  if _h : pos < ctx.input.size then
    if ctx.input.code pos == 93 then ⟨(), pos + 1, []⟩
    else
      let item := rangeItem ctx pos
      let rest := ranges ctx (max (pos + 1) item.next)
      ⟨(), rest.next, item.issues ++ rest.issues⟩
  else ⟨(), pos, [.missing pos]⟩
termination_by ctx.input.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.le_max_left _ _)

def classRanges (ctx : Context) (pos : Nat) : Read Unit :=
  let start := if ctx.input.code (pos + 1) == 94 then pos + 2 else pos + 1
  ranges ctx start

private def sample (s : String) (m : Mode := .unicode) : Read Unit :=
  classRanges (.ascii s m) 0

example : sample "[]x" = ⟨(), 2, []⟩ := by decide +kernel
example : sample "[^-a-z-]" = ⟨(), 8, []⟩ := by decide +kernel
example : sample "[\\b-\\-]" = ⟨(), 7, []⟩ := by decide +kernel
example : sample "[\\d-]" = ⟨(), 5, []⟩ := by decide +kernel
example : sample "[\\d-\\w]" .legacy = ⟨(), 7, []⟩ := by decide +kernel
example : sample "[\\d-\\w]" =
    ⟨(), 7, [⟨.endpoint, 1, 3⟩, ⟨.endpoint, 4, 6⟩]⟩ := by decide +kernel
example : sample "[a-\\p{L}]" =
    ⟨(), 9, [⟨.endpoint, 3, 8⟩]⟩ := by decide +kernel
example : sample "[z-\\x41]" .legacy =
    ⟨(), 8, [⟨.reversedRange, 1, 7⟩]⟩ := by decide +kernel
example : sample "[\\x-a]" = ⟨(), 6, [⟨.hexDigitExpected, 3, 3⟩]⟩ := by decide +kernel
example : sample "[z-a-" = ⟨(), 5, [⟨.reversedRange, 1, 4⟩, .missing 5]⟩ := by decide +kernel

end Spec.TypeScript.Regex
