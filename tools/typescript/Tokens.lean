import Lean.Data.Json
import Spec.TypeScript.Lexical.Projection

open Lean Spec.TypeScript

def main : IO Unit := IO.println (toJson (tokenKinds.map TokenKind.name)).compress
