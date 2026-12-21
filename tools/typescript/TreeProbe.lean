import Lean.Data.Json
import Spec.TypeScript.Checked
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Lexical.Replay
open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Initial

def rangeJson (span : Span) : Json := toJson (span.start, span.stop)

def numericFlags (n : NumericLiteral) : Nat :=
  let base := match n.radix with
    | .decimal => 0
    | .hex => 64
    | .binary => 128
    | .octal => 256
  base + (if n.exponent.isSome then 16 else 0) + (if n.separated then 512 else 0)

example : (replayNumber (ascii " 1_2.3e-4;") ⟨1, 9⟩).map numericFlags = some 528 := by cbv
example : (replayNumber (ascii "0xAB_CD") ⟨0, 7⟩).map numericFlags = some 576 := by cbv
example : replayNumber (ascii "42n") ⟨0, 3⟩ = none := by cbv
example : replayNumber (ascii "1.e2") ⟨0, 1⟩ = none := by cbv

example : (replayStringLiteral (ascii " '\\uD800';") ⟨1, 9⟩).map StringLiteral.value =
    some [0xD800] := by cbv
example : (replayStringLiteral (ascii "\"\\u{1F350}\"") ⟨0, 11⟩).map (fun s => (s.value, s.flags.braced)) =
    some ([0xD83C, 0xDF50], true) := by cbv
example : replayStringLiteral (ascii "'x';") ⟨0, 2⟩ = none := by cbv
example : replayStringLiteral (ascii "'x';") ⟨0, 4⟩ = none := by cbv
example : replayStringLiteral (ascii "'\\9'") ⟨0, 4⟩ = none := by cbv

private def stringAt (src : Source) (span : Span) : IO StringLiteral := do
  let some s := replayStringLiteral src span | throw (IO.userError "Invalid string literal span")
  return s

def fieldJson (src : Source) (span : Span) (visit : Node → IO Json) : Field Node → IO Json
  | .child none | .children none | .absent => pure .null
  | .child (some node) => visit node
  | .children (some items) => do
    let values ← items.values.mapM visit
    return .mkObj [("span", rangeJson items.span), ("values", toJson values),
      ("trailingComma", toJson items.trailingComma)]
  | .spelling => do
    let bytes := ByteArray.mk ((span.bytes src).map Nat.toUInt8).toArray
    let some text := String.fromUTF8? bytes | throw (IO.userError "Invalid UTF-8 spelling")
    return .str text
  | .identifierValue => do
    let some values := replayName src span.start span.stop
      | throw (IO.userError "Invalid identifier spelling")
    if values.isEmpty then throw (IO.userError "Empty identifier")
    let chars ← values.mapM fun value =>
      if h : value.isValidChar then pure (Char.ofNatAux value h)
      else throw (IO.userError "Invalid identifier scalar")
    return .str (String.ofList chars)
  | .keyword .kwConst => pure (.str "const")
  | .keyword _ => throw (IO.userError "Unexpected declaration keyword")
  | .numericFlags => do
    let some n := replayNumber src span | throw (IO.userError "Invalid numeric literal span")
    return toJson (numericFlags n)
  | .stringValue => do return toJson (← stringAt src span).value
  | .hasExtendedUnicodeEscape => do return toJson (← stringAt src span).flags.braced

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

def replyJson (src : Source) (parsed : Reply Node) (checked : Option Json := none) : IO Json := do
  match parsed with
  | .hit tree _ trace =>
    let value ← treeJson src ((src.length + 1) * 20) tree
    let tokens := trace.tokens.map fun t => (t.goal.name, t.row)
    let fields := [("tree", value), ("marks", toJson (trace.marks.map markJson)),
      ("trace", toJson tokens)]
    let some checked := checked | return .mkObj fields
    return .mkObj (("checked", checked) :: fields)
  | .fail (.syntaxError pos) => return errorJson "syntaxError" pos
  | .fail (.lexical d) =>
    match d.kind with
    | .invalidUtf8 | .unterminatedComment | .unterminatedRegex | .unexpectedByte | .leadingZero
    | .misplacedHashbang | .conflictMarker | .unexpectedEndOfText | .unterminatedUnicodeEscape
    | .numericSeparator | .consecutiveNumericSeparators | .legacyOctal
    | .digitExpected | .binaryDigitExpected | .octalDigitExpected | .hexDigitExpected
    | .identifierAfterNumber | .bigintExponent | .bigintFraction
    | .unterminatedString | .unicodeOutOfRange | .legacyOctalEscape | .nonOctalDecimalEscape
    | .unterminatedTemplate | .unexpectedJsxRightBrace | .unexpectedJsxGreater | .nonTextFile =>
      return errorJson d.kind.name d.offset
    | .invalidPosition => throw (IO.userError "Invalid scanner position")
  | .fail _ => throw (IO.userError "Unexpected internal parser failure")

def parseJson (src : Source) (mode : Mode) (checks : Bool) (depth : Option Nat) : IO Json :=
  let parsed := match depth with
    | none => parseFile src mode
    | some n => Initial.parse src mode n
  if checks then
    match finishChecked src parsed, depth with
    | .hit tree next trace, _ => replyJson src (.hit tree next trace) (some .null)
    | .fail .exhausted, some _ => pure (.mkObj [("error", .str "exhausted")])
    | .fail reason, _ => replyJson src (.fail reason)
    | .violation (.duplicateJsxAttribute pos), _ =>
      replyJson src parsed (some (errorJson "duplicateJsxAttribute" pos))
  else replyJson src parsed

def decimal (s : String) : Option Nat := do
  guard (s.all Char.isDigit)
  s.toNat?

def byte (s : String) : Option Nat := do
  let n ← decimal s
  guard (n ≤ 255)
  return n

def main (args : List String) : IO Unit := do
  let (checks, depth) ← match args with
    | [] => pure (false, none)
    | ["--checks"] => pure (true, none)
    | ["--checks", "--depth", text] => do
      let some n := decimal text | throw (IO.userError "Expected an unsigned decimal depth")
      pure (true, some n)
    | _ => throw (IO.userError "Expected no arguments, --checks, or --checks --depth <n>")
  for line in ← (← IO.getStdin).lines do
    let dialect :: fields := line.splitOn " " | throw (IO.userError "Missing dialect")
    let mode ← match dialect with
      | "ts" => pure Mode.ts
      | "tsx" => pure Mode.tsx
      | _ => throw (IO.userError s!"Unknown dialect {dialect}")
    let some src := fields.mapM byte | throw (IO.userError "Expected decimal bytes in 0–255")
    IO.println (← parseJson src mode checks depth).compress
