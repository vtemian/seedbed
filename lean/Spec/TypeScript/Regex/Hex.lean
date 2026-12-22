import Spec.TypeScript.Regex.Core
import Spec.TypeScript.Lexical.Escape

namespace Spec.TypeScript.Regex

def View.hexRun (v : View) (pos acc : Nat) : Nat → HexRun
  | 0 => ⟨acc, pos⟩
  | fuel + 1 =>
    match hexDigit (v.code pos) with
    | none => ⟨acc, pos⟩
    | some digit => v.hexRun (pos + 1) (min beyond (acc * 16 + digit)) fuel

theorem View.hexRun_bounds (v : View) (pos acc fuel : Nat) :
    pos ≤ (v.hexRun pos acc fuel).next ∧ (v.hexRun pos acc fuel).next ≤ pos + fuel := by
  induction fuel generalizing pos acc with
  | zero => simp [hexRun]
  | succ fuel ih =>
    rw [hexRun]
    split
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    next digit _ =>
      obtain ⟨lo, hi⟩ := ih (pos + 1) (min beyond (acc * 16 + digit))
      exact ⟨Nat.le_trans (Nat.le_succ _) lo,
        Nat.le_trans hi (Nat.le_of_eq (Nat.add_right_comm pos 1 fuel))⟩

private def bracedHex (ctx : Context) (pos : Nat) : Read Nat :=
  let v := ctx.input
  let start := pos + 3
  let r := v.hexRun start 0 (v.size - start)
  let digits := if r.next == start then [Issue.mk .hexDigitExpected start start]
    else if r.value == beyond then [Issue.mk .escapeScalar start r.next]
    else []
  let closed := v.code r.next == 125
  let stop := if closed then r.next + 1 else r.next
  let ending := if closed then [] else
    [Issue.mk (if r.next ≥ v.size then .unexpectedEnd else .escapeBrace) r.next r.next]
  let mode := if ctx.mode.wide then [] else [Issue.mk .legacyUnicode pos stop]
  let value := if digits.isEmpty && closed then r.value else beyond
  ⟨value, stop, digits ++ ending ++ mode⟩

private def fixedHex (ctx : Context) (pos count : Nat) : Read Nat :=
  let v := ctx.input
  let r := v.hexRun (pos + 2) 0 count
  if r.next != pos + 2 + count then
    ⟨beyond, r.next, [⟨.hexDigitExpected, r.next, r.next⟩]⟩
  else
    let first := Read.mk r.value r.next []
    if ctx.mode.wide ∧ 0xD800 ≤ r.value ∧ r.value < 0xDC00 ∧ r.next + 6 < v.size ∧
        v.code r.next = 92 ∧ v.code (r.next + 1) = 117 then
      let low := v.hexRun (r.next + 2) 0 4
      if low.next = r.next + 6 ∧ 0xDC00 ≤ low.value ∧ low.value < 0xE000 then
        ⟨0x10000 + (r.value - 0xD800) * 1024 + (low.value - 0xDC00), low.next, []⟩
      else first
    else first

def hexEscape (ctx : Context) (pos : Nat) : Read Nat :=
  if ctx.input.code (pos + 1) == 120 then fixedHex ctx pos 2
  else if ctx.input.code (pos + 2) == 123 then bracedHex ctx pos
  else fixedHex ctx pos 4

private def sample (s : String) (m : Mode := .unicode) : Read Nat :=
  hexEscape (.ascii s m) 0

example : sample "\\x4A!" = ⟨74, 4, []⟩ := by decide +kernel
example : sample "\\x4" = ⟨beyond, 3, [⟨.hexDigitExpected, 3, 3⟩]⟩ := by decide +kernel
example : sample "\\u01z" = ⟨beyond, 4, [⟨.hexDigitExpected, 4, 4⟩]⟩ := by decide +kernel
example : sample "\\u{1f350}" = ⟨0x1F350, 9, []⟩ := by decide +kernel
example : sample "\\u{41}" .legacy = ⟨65, 6, [⟨.legacyUnicode, 0, 6⟩]⟩ := by decide +kernel
example : sample "\\u{}" = ⟨beyond, 4, [⟨.hexDigitExpected, 3, 3⟩]⟩ := by decide +kernel
example : sample "\\u{110000f}" =
    ⟨beyond, 11, [⟨.escapeScalar, 3, 10⟩]⟩ := by decide +kernel
example : sample "\\u{41!" = ⟨beyond, 5, [⟨.escapeBrace, 5, 5⟩]⟩ := by decide +kernel
example : sample "\\u{" .legacy =
    ⟨beyond, 3, [⟨.hexDigitExpected, 3, 3⟩, ⟨.unexpectedEnd, 3, 3⟩,
      ⟨.legacyUnicode, 0, 3⟩]⟩ := by decide +kernel
example : sample "\\uD83C\\uDF50!" .sets = ⟨0x1F350, 12, []⟩ := by decide +kernel
example : sample "\\uD83C\\uDF50" = ⟨0xD83C, 6, []⟩ := by decide +kernel
example : sample "\\uD83C\\uDF50!" .legacy = ⟨0xD83C, 6, []⟩ := by decide +kernel
example : sample "\\uD83C\\u{DF50}" = ⟨0xD83C, 6, []⟩ := by decide +kernel

end Spec.TypeScript.Regex
