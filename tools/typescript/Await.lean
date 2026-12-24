import Spec.TypeScript.Await
open Spec.TypeScript Spec.TypeScript.Initial

private def bit : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

private def decimal (s : String) : Option Nat := do
  guard (s.all Char.isDigit)
  s.toNat?

private def mark (s : String) : Option AwaitMark := do
  let [start, possible, active] := s.splitOn ":" | none
  return ⟨← decimal start, ← bit possible, ← bit active⟩

private def fields (s : String) : List String :=
  if s.isEmpty then [] else s.splitOn ","

private def increasing (xs : List Nat) : Bool :=
  (xs.zip xs.tail).all fun (a, b) => decide (a < b)

private def decisions (input : String) : IO String := do
  let [name, flag, marks, ends] := input.splitOn "|"
    | throw (IO.userError "Expected name|external|marks|ends")
  let some kind := FileKind.ofName name | throw (IO.userError s!"Unsupported filename {name}")
  let some external := bit flag | throw (IO.userError s!"Invalid module flag in {name}")
  let some items := (fields marks).mapM mark | throw (IO.userError s!"Invalid marks in {name}")
  let some stops := (fields ends).mapM decimal | throw (IO.userError s!"Invalid ends in {name}")
  unless increasing (items.map AwaitMark.start) && increasing (0 :: stops) do
    throw (IO.userError s!"Unordered statements in {name}")
  let mut cursor := AwaitCursor.beginFile id kind external items
  let mut result := []
  for stop in stops do
    let active := (AwaitCursor.context kind external cursor).flags.awaitContext
    let (expected, code) ← match cursor with
      | .done => throw (IO.userError s!"No statement decision in {name} ending at {stop}")
      | .retain original _ => pure (false, s!"k{original.start}")
      | .reparse _ => pure (true, "a")
    unless active == expected do
      throw (IO.userError s!"Wrong await context in {name} ending at {stop}")
    result := code :: result
    cursor := AwaitCursor.advance id kind external cursor stop
  return String.intercalate "," result.reverse

def main (args : List String) : IO Unit := do
  for input in args do IO.println (← decisions input)
