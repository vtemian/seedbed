import Spec.TypeScript.Full.Grammar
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

private def checkRule (src : Source) (mode : Mode) (site : SemicolonSite) (pos : Nat)
    (token : Token) (expected : Option Terminator) : IO Unit := do
  let call := run Full.grammar src (Full.ranks.fuel src)
  let (rule, result) : Rule × Reply Terminator := match site with
    | .statement => (.terminator, call .terminator (.root mode) pos)
    | .doWhile => (.do_while_terminator, call .do_while_terminator (.root mode) pos)
    | .forHeader => (.for_separator, call .for_separator (.root mode) pos)
  let mismatch := IO.userError s!"Terminator mismatch for {repr site} at byte {pos}"
  match expected, result with
  | none, .fail .miss => pure ()
  | some want, .hit value stop trace =>
    let tokens := match want with
      | .written _ => [token]
      | .inserted _ _ => []
    unless value == want && stop == want.stop && trace.tokens == tokens do throw mismatch
    let some mark := trace.marks.head? | throw mismatch
    unless mark.rule == rule && mark.start == pos && mark.stop == stop do throw mismatch
  | _, _ => throw mismatch

private def probe (input : String) : IO String := do
  let [dialect, location, offset, text] := input.splitOn "|"
    | throw (IO.userError "Expected mode|site|pos|text")
  let some mode := parseMode dialect | throw (IO.userError s!"Unknown mode {dialect}")
  let some site := parseSite location | throw (IO.userError s!"Unknown semicolon site {location}")
  let some pos := decimal offset | throw (IO.userError s!"Invalid byte offset {offset}")
  let src := Spec.Lexical.utf8_text text
  match scan src pos .normal mode with
  | .error e => throw (IO.userError s!"Lexical error {repr e.kind} at byte {e.offset}")
  | .ok token =>
    let expected := termination site pos token
    checkRule src mode site pos token expected
    match expected with
    | some (.written span) => return s!"written@{span.start}:{span.stop}"
    | some (.inserted atPos _) => return s!"inserted@{atPos}"
    | none => return "miss"

def main (args : List String) : IO Unit := do
  for input in args do IO.println (← probe input)
