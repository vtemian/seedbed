import Lean.Data.Json
import Spec.TypeScript.Fuel
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Projection
open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Initial

def rangeJson (span : Span) : Json := toJson (span.start, span.stop)

def fieldJson (src : Source) (span : Span) (visit : Node → IO Json) : Field Node → IO Json
  | .child none | .children none => pure .null
  | .child (some node) => visit node
  | .children (some items) => do
    let values ← items.values.mapM visit
    return .mkObj [("span", rangeJson items.span), ("values", toJson values),
      ("trailingComma", toJson items.trailingComma)]
  | .spelling => do
    let bytes := ByteArray.mk ((span.bytes src).map Nat.toUInt8).toArray
    let some text := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8 spelling")
    return .str text
  | .keyword .kwConst => pure (.str "const")
  | .keyword _ => throw (IO.userError "Unexpected declaration keyword")
  | .count n => pure (toJson n)

def treeJson (src : Source) : Nat → Node → IO Json
  | 0, _ => throw (IO.userError "Tree projection exceeded its depth bound")
  | n + 1, node => do
    let (kind, fields) := node.kind.project
    let values ← fields.mapM fun (name, field) => do
      return (name, ← fieldJson src node.span (treeJson src n) field)
    return .mkObj [("kind", .str kind), ("span", rangeJson node.span), ("fields", toJson values)]

def markJson (m : Mark) : Json :=
  let name := catalogue.2[m.rule.ctorIdx]'(by cases m.rule <;> decide)
  .arr #[.str (name ++ "." ++ m.label), toJson m.start, toJson m.stop]

def errorJson (kind : String) (pos : Nat) : Json :=
  .mkObj [("error", .str kind), ("offset", toJson pos)]

def parseJson (src : Source) (mode : Mode) : IO Json := do
  match parseFile src mode with
  | .hit tree _ trace =>
    let value ← treeJson src ((src.length + 1) * 20) tree
    let tokens := trace.tokens.map fun t => (t.goal.name, t.row)
    return .mkObj [("tree", value), ("marks", toJson (trace.marks.map markJson)),
      ("trace", toJson tokens)]
  | .fail (.syntaxError pos) => return errorJson "syntaxError" pos
  | .fail (.lexical d) =>
    match d.kind with
    | .unterminatedComment | .unterminatedRegex | .unexpectedByte | .leadingZero =>
      return errorJson d.kind.name d.offset
    | .invalidPosition => throw (IO.userError "Invalid scanner position")
  | .fail _ => throw (IO.userError "Unexpected internal parser failure")

def byte (s : String) : Option Nat := do
  guard (s.all Char.isDigit)
  let n ← s.toNat?
  guard (n ≤ 255)
  return n

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let dialect :: fields := line.splitOn " " | throw (IO.userError "Missing dialect")
    let mode ← match dialect with
      | "ts" => pure Mode.ts
      | "tsx" => pure Mode.tsx
      | _ => throw (IO.userError s!"Unknown dialect {dialect}")
    let some src := fields.mapM byte | throw (IO.userError "Expected decimal bytes in 0–255")
    IO.println (← parseJson src mode).compress
