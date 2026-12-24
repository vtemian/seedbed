import Lean.Data.Json
import Spec.TypeScript.Full.FileBodies

open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Full

private def spanJson (s : Span) : Json := toJson (s.start, s.stop)

private def pragmaJson (p : Pragma) : Json :=
  let key := match p.name with
    | .reference => "reference"
    | .amdModule => "amd-module"
    | .amdDependency => "amd-dependency"
  toJson (key, spanJson p.range)

private def issueJson : PragmaIssue → Json
  | .invalidReference s => toJson (1084, spanJson s)
  | .invalidMode s => toJson (1453, spanJson s)
  | .duplicateModule s => toJson (2458, spanJson s)

private def sample (body : FileBody) (choice : Alternative body.rule) (text suffix : String)
    (kind : FileKind) : IO Json := do
  let id := body.rule.name ++ "." ++ choice.val
  let src := Initial.ascii text
  let .ok file := readSourceFile src kind | throw (IO.userError s!"Parse failed for {id} in {suffix}")
  unless body.run kind src == some choice do
    throw (IO.userError s!"Unexpected choice for {id} in {suffix}")
  let ps := filePragmas src
  let fields := pragmaFields ps
  let noDefault := ps.any fun p => match p with
    | .reference _ .noDefaultLib => true
    | _ => false
  let raw := fun (s : Span) => String.ofList ((s.bytes src).map Char.ofNat)
  let refs := fun (xs : List FileReference) => toJson (xs.map fun r => spanJson r.value)
  let deps := fields.dependencies.map fun (path, name) => (raw path, name.map raw)
  let first := file.first.map fun x => Json.arr #[toJson x.item.start, toJson x.item.stop,
    toJson x.mark.possible, toJson x.mark.active]
  let selected := file.selected.items.map fun e =>
    Json.arr #[toJson e.start, toJson e.stop, toJson (e.pass == .reparse)]
  let operations := Json.mkObj [
    ("source_file", toJson ((sourceBody.run kind src).map (·.val))),
    ("pragma", toJson ((pragmaBody.run kind src).map (·.val))),
    ("reference_directive", toJson ((referenceBody.run kind src).map (·.val))),
    ("amd_directive", toJson ((amdBody.run kind src).map (·.val))),
    ("external_module_indicator", toJson ((indicatorBody.run kind src).map (·.val))),
    ("reparse_module", toJson ((reparseBody.run kind src).map (·.val)))]
  return .mkObj [("id", .str id), ("suffix", .str suffix), ("text", .str text),
    ("operations", operations),
    ("pragmas", toJson (ps.map pragmaJson)), ("noDefaultLib", toJson noDefault),
    ("files", refs fields.files), ("types", refs fields.types), ("libs", refs fields.libs),
    ("moduleName", toJson (fields.moduleName.map raw)), ("dependencies", toJson deps),
    ("diagnostics", toJson ((pragmaIssues ps).map issueJson)),
    ("indicator", toJson (file.indicator.map fun n => spanJson n.span)),
    ("reparsed", toJson (needsReparse file.first)), ("first", toJson first), ("selected", toJson selected)]

def main : IO Unit := do
  let mut rows := #[]
  for body in fileBodies do
    for choice in body.rule.choices, text in body.samples do
      for (suffix, kind) in [("ts", FileKind.ts), ("tsx", FileKind.tsx)] do
        rows := rows.push (← sample body choice text suffix kind)
  IO.println (Json.arr rows).compress
