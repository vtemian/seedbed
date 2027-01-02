import Spec.Rust.Lifetime

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (reader, fields) := match line.trimAscii.toString.splitOn " " with
      | "raw" :: rest => ("raw", rest)
      | "life" :: rest => ("life", rest)
      | fields => ("word", fields)
    let some (pos :: src) := fields.mapM String.toNat?
      | throw (IO.userError s!"Malformed request {line}")
    unless pos < USize.size && src.all (· < 256) do
      throw (IO.userError s!"Out of range {line}")
    if reader == "life" then
      match Spec.Rust.rawLifetime src pos with
      | .ok (some stop) => IO.println s!"raw_lifetime {stop}"
      | .error (.reservedRaw stop) => IO.println s!"reserved {stop}"
      | .error (.unknownPrefix stop) => IO.println s!"unknown {stop}"
      | .error (.quotedRaw stop) => IO.println s!"quoted {stop}"
      | .ok none => IO.println "miss"
    else if reader == "raw" then
      match Spec.Rust.rawIdentifier src pos with
      | .ok (some stop) => IO.println s!"raw_word {stop}"
      | .error stop => IO.println s!"reserved {stop}"
      | .ok none => IO.println "miss"
    else IO.println (Spec.Rust.identifierOrKeywordEnd src pos)
