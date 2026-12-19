import Proofs.TypeScript.Obligations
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
  IO.println "\nrule\tproof\tmodule\twitness"
  for task in Proofs.TypeScript.obligations do
    let rule ← match task.rule with
      | none => pure "-"
      | some r => do
        let some name := catalogue.2[r.ctorIdx]? | throw (IO.userError "Unknown rule")
        pure name
    IO.println s!"{rule}\t{task.proofName}\t{task.proofModule}\t{task.witnessName}"
