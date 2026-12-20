import Lean.Data.Json
import Spec.TypeScript.Lexical.Punctuators
import Spec.TypeScript.Lexical.Projection

open Lean Spec.TypeScript

def main : IO Unit := do
  let spellings := punctuatorSpellings.map fun entry =>
    Json.mkObj [("kind", toJson entry.1.name), ("text", toJson (String.ofList (entry.2.map Char.ofNat))),
      ("ordinary", toJson (ordinaryPunctuators.contains entry))]
  let collisions := punctuatorCollisions.map fun (short, long) => [short.name, long.name]
  IO.println (Json.mkObj [("spellings", toJson spellings), ("collisions", toJson collisions)]).compress
