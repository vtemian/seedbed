import Spec.Rust.Identifier

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (pos :: src) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Malformed request {line}")
    unless pos < USize.size && src.all (· < 256) do
      throw (IO.userError s!"Out of range {line}")
    IO.println (Spec.Rust.identifierOrKeywordEnd src pos)
