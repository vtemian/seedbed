import Lean.Data.Json
import Spec.TypeScript.NameRole

open Lean Spec.TypeScript Spec.TypeScript.Initial

def main : IO Unit := do
  let roles : List NameRole := [.ordinary, .property, .genericType]
  let rows := tokenKinds.map fun kind => (kind.name, roles.map (·.accepts kind))
  IO.println (Json.mkObj [("goals", toJson goalNames), ("rows", toJson rows)]).compress
