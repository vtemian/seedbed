import Spec.PHP.Full.Names

open Spec.PHP.Full

def kind : NameShape → Nat
  | .simple => 262
  | .absolute => 263
  | .relative => 264
  | .qualified => 265
  | .separator => 403

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  let mut parsed := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let some (mode :: start :: token :: stop :: parse :: src) :=
      (row.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Invalid PHP output {row}")
    let actual : Option (Nat × Nat) := match mode with
      | 0 => (Label.read (src.drop start) start).map fun j => (262, j)
      | 1 => (Label.readVariable (src.drop start) start).map fun j => (266, j)
      | _ => (Name.read src start).map fun n => (kind n.shape, n.stop)
    unless actual.getD (0, 0) = (token, stop) do
      throw (IO.userError s!"Lean gave {repr actual} for PHP row {row}")
    count := count + 1
    parsed := parsed + parse
  unless count = 2 * 65536 + 4 + 3 * 512 + 15 ∧ parsed = 70687 do
    throw (IO.userError s!"Incomplete run with {count} raw and {parsed} parse probes")
  IO.println s!"Rust and Lean matched {count} raw and {parsed} parsed label, variable and name probes"
