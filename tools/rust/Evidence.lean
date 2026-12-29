import Proofs.Rust.Coverage

def main : IO Unit := do
  for entry in seedbed_rust.evidence do
    let (fn, proof) := match entry.correspondence with
      | some c => (toString c.function, toString (c.function.appendAfter "_spec"))
      | none => ("-", "-")
    let tests := if entry.tests.isEmpty then "-" else String.intercalate "," entry.tests
    IO.println (String.intercalate "\t" [entry.key, toString entry.spec, fn, proof, tests])
