import Spec.TypeScript.Inventory
open Spec.TypeScript

def modesText : Modes → String
  | .both => "ts,tsx"
  | .ts => "ts"
  | .tsx => "tsx"

def main : IO Unit := do
  let rows := inventory.flatMap fun (key, rule) =>
    rule.alts.map fun a => s!"{key}.{a.label}\t{modesText a.modes}\t{a.owner}"
  IO.println "id\tmodes\towner"
  for row in rows.mergeSort do IO.println row
