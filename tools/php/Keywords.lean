import Spec.PHP.Full.KeywordKey
import Std.Data.HashSet

open Spec.PHP.Full.Keyword

def nearMiss (text : List Nat) : Bool :=
  entries.any fun row => [95, 48, 128, 255].any fun suffix => text == row.1 ++ [suffix]

example : nearMiss [105, 102, 255] := by decide +kernel
example : nearMiss [105, 70, 255] = false := by decide +kernel
example : nearMiss [105, 102, 57] = false := by decide +kernel
example : nearMiss [] = false := by decide +kernel

def main : IO Unit := do
  let input ← IO.getStdin
  let mut remaining := entries
  let mut seen : Std.HashSet (List Nat) := {}
  let mut hits := 0
  let mut misses := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let some (token :: text) := (row.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"Invalid PHP output {row}")
    if seen.contains text then throw (IO.userError s!"Duplicate spelling in {row}")
    seen := seen.insert text
    let actual := candidate text
    let indexed := packedCandidate text
    unless actual = token ∧ indexed = token do
      throw (IO.userError s!"Lean gave {actual} and packed lookup gave {indexed} for PHP row {row}")
    if token = 262 then
      unless nearMiss text do throw (IO.userError s!"Unexpected near miss in {row}")
      misses := misses + 1
    else
      remaining := remaining.erase (text, token)
      hits := hits + 1
  let expected := entries.foldl (fun n row => n + 2 ^ (row.1.filter (· != 95)).length) 0
  unless remaining.isEmpty && hits == expected && misses == entries.length * 4 do
    throw (IO.userError s!"Incomplete run with {hits} hits and {misses} misses, missing {repr remaining}")
  IO.println s!"Rust and Lean matched {hits} capitalizations of {entries.length} keyword candidates and {misses} near misses"
