import Spec.TypeScript.Lexical.Line
open Spec.TypeScript

def decimal (field : String) : Option Nat := do
  guard (field.all Char.isDigit)
  field.toNat?

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let some (pos :: src) := (line.splitOn " ").mapM decimal
      | throw (IO.userError "Expected a decimal position and space-separated bytes")
    unless src.all (· ≤ 255) do
      throw (IO.userError "Byte outside 0–255")
    match lineTerminatorSequence src pos with
    | some stop => IO.println stop
    | none => IO.println "none"
