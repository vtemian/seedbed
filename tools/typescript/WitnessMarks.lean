import Lean.Data.Json
import Spec.TypeScript.Full.SourceFile

open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full

private def marks (kind : FileKind) (src : Source) : Json :=
  match parseFile src kind with
  | .error _ => .null
  | .ok file =>
    toJson (file.trace.marks.map fun m =>
      Json.arr #[.str (m.rule.name ++ "." ++ m.label), toJson m.start, toJson m.stop])

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let name :: fields := line.splitOn " " | throw (IO.userError "Missing file name")
    let some kind := FileKind.ofName name | throw (IO.userError name)
    let some src := fields.mapM String.toNat? | throw (IO.userError "Expected decimal bytes")
    IO.println (marks kind src).compress
