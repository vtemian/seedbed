import Spec.TypeScript.FileKind

open Spec.TypeScript

def kindName : FileKind → String
  | .ts => "ts"
  | .tsx => "tsx"
  | .mts => "mts"
  | .cts => "cts"
  | .dts => "dts"
  | .dmts => "dmts"
  | .dcts => "dcts"

def main (names : List String) : IO Unit := do
  for name in names do
    match FileKind.ofName name with
    | none => IO.println "-"
    | some kind =>
      let mode := kindName (FileKind.ofMode kind.mode)
      IO.println (String.intercalate "\t" [kindName kind, mode, toString kind.ambient,
        toString kind.restrictAngles, toString (kind.reparseAwait false true),
        toString (kind.reparseAwait true true)])
