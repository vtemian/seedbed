import Spec.TypeScript.Full.TerminatorEval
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
  let some pos := decimal offset | throw (IO.userError s!"Invalid byte offset {offset}")
  let src := Spec.Lexical.utf8_text text
  match scan src pos .normal mode with
  | .error e => throw (IO.userError s!"Lexical error {repr e.kind} at byte {e.offset}")
  | .ok token =>
    let depth := Full.ranks.fuel src
    let (result, expected) ← if location == "typeMember" then
        pure (Initial.run Full.grammar src depth .type_member_terminator (.root mode) pos,
          Full.typeMemberReply pos token)
      else do
        let some site := parseSite location | throw (IO.userError s!"Unknown terminator site {location}")
        pure (Full.runTermination src (.root mode) pos depth site, Full.terminationReply site pos token)
    unless result == expected do
      throw (IO.userError s!"Terminator mismatch for {location} at byte {pos}")
    match result with
    | .hit (.written span) _ _ => return s!"written@{span.start}:{span.stop}"
    | .hit (.inserted atPos _) _ _ => return s!"inserted@{atPos}"
    | .fail .miss => return "miss"
    | .fail _ => throw (IO.userError s!"Unexpected terminator failure at byte {pos}")

def main (args : List String) : IO Unit := do
  for input in args do IO.println (← probe input)
