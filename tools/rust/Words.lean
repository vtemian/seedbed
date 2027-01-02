import Spec.Rust.Raw

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (raw, fields) := match line.trimAscii.toString.splitOn " " with
      | "raw" :: rest => (true, rest)
      | fields => (false, fields)
    let some (pos :: src) := fields.mapM String.toNat?
      | throw (IO.userError s!"Malformed request {line}")
    unless pos < USize.size && src.all (· < 256) do
      throw (IO.userError s!"Out of range {line}")
    if raw then
      match Spec.Rust.rawIdentifier src pos with
      | .ok (some stop) => IO.println s!"raw_word {stop}"
      | .error stop => IO.println s!"reserved {stop}"
      | .ok none => IO.println "miss"
    else IO.println (Spec.Rust.identifierOrKeywordEnd src pos)
