import Spec.TypeScript.Lexical.Scan
import Spec.TypeScript.Terminator
open Spec.TypeScript Spec.TypeScript.Initial

private def parseMode : String → Option Mode
  | "ts" => some .ts
  | "tsx" => some .tsx
  | _ => none

private def parseSite : String → Option SemicolonSite
  | "statement" => some .statement
  | "doWhile" => some .doWhile
  | "forHeader" => some .forHeader
  | _ => none

private def decimal (s : String) : Option Nat := do
  guard (s.all Char.isDigit)
  s.toNat?

private def probe (input : String) : IO String := do
  let [dialect, location, offset, text] := input.splitOn "|"
    | throw (IO.userError "Expected mode|site|pos|text")
  let some mode := parseMode dialect | throw (IO.userError s!"Unknown mode {dialect}")
  let some site := parseSite location | throw (IO.userError s!"Unknown semicolon site {location}")
  let some pos := decimal offset | throw (IO.userError s!"Invalid byte offset {offset}")
  match scan (Spec.Lexical.utf8_text text) pos .normal mode with
  | .error e => throw (IO.userError s!"Lexical error {repr e.kind} at byte {e.offset}")
  | .ok token =>
    match termination site pos token with
    | some (.written span) => return s!"written@{span.start}:{span.stop}"
    | some (.inserted atPos _) => return s!"inserted@{atPos}"
    | none => return "miss"

def main (args : List String) : IO Unit := do
  for input in args do IO.println (← probe input)
