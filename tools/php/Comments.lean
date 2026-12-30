import Spec.PHP.Full.Comments

open Spec.PHP.Full

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  let mut parsed := 0
  let mut errors := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (kind :: stop :: start :: prop :: parse :: bad :: src) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Invalid PHP output {line}")
    let result := Comment.read src start (prop == 1)
    let actual := match result with
      | some c => (c.kind, c.stop, c.unfinished)
      | none => (0, 0, false)
    unless actual = (kind, stop, bad == 1) do
      throw (IO.userError s!"Lean gave {repr actual} for PHP row {line}")
    count := count + 1
    parsed := parsed + parse
    errors := errors + bad
  unless count = 3 * 65536 + 20 ∧ parsed = count - 5 * 256 do
    throw (IO.userError s!"Incomplete run with {count} raw and {parsed} parse probes")
  IO.println s!"Matched {count} raw and {parsed} parse probes including {errors} unterminated blocks"
