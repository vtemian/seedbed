import Lean.Data.Json
import Spec.TypeScript.Full.CheckAbrupt
import Spec.TypeScript.Full.CheckJump
import Spec.TypeScript.Full.CheckStrict
import Spec.TypeScript.Full.CheckLoop
import Spec.TypeScript.Full.CheckVariable
import Spec.TypeScript.Full.CheckDialect

open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full

private def issueJson (i : SyntaxIssue) : Json :=
  .arr #[.str (i.rule.name ++ "." ++ i.alternative.val), toJson (i.span.start, i.span.stop)]

private def checks := dialectChecks ++ variableChecks ++ loopChecks ++ directiveChecks ++ strictChecks ++ jumpChecks ++ abruptChecks

private def result (src : Source) (kind : FileKind) : Json :=
  match parseFile src kind with
  | .error _ => .str "parse error"
  | .ok file =>
    let found := candidates checks file.env file.tree
    .mkObj [("first", toJson ((firstIssue found).map issueJson)),
      ("all", toJson (found.map issueJson))]

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let name :: fields := line.splitOn " " | throw (IO.userError "Missing file name")
    let some kind := FileKind.ofName name | throw (IO.userError name)
    let some src := fields.mapM String.toNat? | throw (IO.userError "Expected decimal bytes")
    IO.println (result src kind).compress
