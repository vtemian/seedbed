import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Lexical.Scan
open Spec.TypeScript

def parseMode : String → Option Mode
  | "ts" => some .ts
  | "tsx" => some .tsx
  | _ => none

def parseGoal : String → Option Goal
  | "normal" => some .normal
  | "typeDelimiter" => some .typeDelimiter
  | "regex" => some .regex
  | "jsxTag" => some .jsxTag
  | _ => none

def decimal (field : String) : Option Nat := do
  guard (field.all Char.isDigit)
  field.toNat?

def positionAndBytes (fields : List String) : IO (Nat × Source) := do
  let some (pos :: src) := fields.mapM decimal
    | throw (IO.userError "Expected a decimal position and space-separated bytes")
  unless src.all (· ≤ 255) do
    throw (IO.userError "Byte outside 0–255")
  return (pos, src)

def lineQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  match lineTerminatorSequence src pos with
  | some stop => return toString stop
  | none => return "none"

def scanQuery (fields : List String) : IO String := do
  let dialect :: tag :: rest := fields | throw (IO.userError "Missing mode or lexical goal")
  let some mode := parseMode dialect | throw (IO.userError s!"Unknown mode {dialect}")
  let some goal := parseGoal tag | throw (IO.userError s!"Unknown lexical goal {tag}")
  let (pos, src) ← positionAndBytes rest
  return (Initial.scan src pos goal mode).row

def main (args : List String) : IO Unit := do
  let query ← match args with
    | ["line"] => pure lineQuery
    | ["scan"] => pure scanQuery
    | _ => throw (IO.userError "Expected line or scan")
  for line in ← (← IO.getStdin).lines do
    IO.println (← query (line.splitOn " "))
