import Lean.Data.Json
import Spec.TypeScript.Lexical.IdentifierClass

open Lean Spec.TypeScript

def main : IO Unit := do
  let ascii := List.range 128
  let data := Json.mkObj [
    ("version", toJson unicodeVersion),
    ("start", toJson idStartRanges),
    ("part", toJson idContinueRanges),
    ("asciiStart", toJson (ascii.filter identifierStartCode)),
    ("asciiPart", toJson (ascii.filter identifierPartCode))]
  IO.println data.compress
