import Spec.TypeScript.Await

namespace Spec.TypeScript.Initial.AwaitExamples

private def plain (start : Nat) : AwaitMark := ⟨start, false, false⟩
private def candidate (start : Nat) : AwaitMark := ⟨start, true, false⟩
private def active (start : Nat) : AwaitMark := ⟨start, true, true⟩

private def targets := [plain 12, candidate 16, candidate 20, active 24, plain 28]
private def items := candidate 4 :: candidate 8 :: targets
private def first := AwaitCursor.beginFile id .tsx true (plain 0 :: items)
private def next := AwaitCursor.advance (α := AwaitMark) id .tsx true

example : AwaitCursor.beginFile id .tsx true ([] : List AwaitMark) = .done := by decide +kernel
example : first = .retain (plain 0) items := by decide +kernel
example : next first 4 = .reparse targets := by decide +kernel
example : AwaitCursor.beginFile id .tsx true items = .reparse targets := by decide +kernel

example : next (.reparse targets) 10 = .reparse targets := by decide +kernel
example : next (.reparse targets) 12 =
    .retain (plain 12) [candidate 16, candidate 20, active 24, plain 28] := by decide +kernel
example : next (next (.reparse targets) 12) 16 =
    .reparse [active 24, plain 28] := by decide +kernel
example : next (.reparse targets) 17 = .reparse [active 24, plain 28] := by decide +kernel
example : next (.reparse targets) 26 = .reparse [active 24, plain 28] := by decide +kernel
example : next (.reparse [active 24, plain 28]) 24 =
    .retain (active 24) [plain 28] := by decide +kernel

example : AwaitCursor.beginFile id .ts true [candidate 0, candidate 4] = .reparse [] := by
  decide +kernel
example : AwaitCursor.beginFile id .ts true [active 0] = .retain (active 0) [] := by
  decide +kernel
example : AwaitCursor.beginFile id .mts false [candidate 0] = .retain (candidate 0) [] := by
  decide +kernel
example : AwaitCursor.beginFile id .dmts true [candidate 0] = .retain (candidate 0) [] := by
  decide +kernel

example : (AwaitCursor.context .tsx true (next first 4)).flags.awaitContext = true := by
  decide +kernel
example : (AwaitCursor.context .tsx true first).flags.awaitContext = false := by decide +kernel

end Spec.TypeScript.Initial.AwaitExamples
