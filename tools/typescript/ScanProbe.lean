import Spec.TypeScript.Lexical.IdentifierUnit
import Spec.TypeScript.Lexical.KeywordToken
import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Lexical.Scan
import Spec.TypeScript.Lexical.Utf8
import Spec.TypeScript.NameRole
open Spec.TypeScript

def parseMode : String → Option Mode
  | "ts" => some .ts
  | "tsx" => some .tsx
  | _ => none

def parseGoal : String → Option Goal
  | "normal" => some .normal
  | "typeDelimiter" => some .typeDelimiter
  | "regex" => some .regex
  | "jsxTag" => some .jsxTag
  | _ => none

def decimal (field : String) : Option Nat := do
  guard (field.all Char.isDigit)
  field.toNat?

def positionAndBytes (fields : List String) : IO (Nat × Source) := do
  let some (pos :: src) := fields.mapM decimal
    | throw (IO.userError "Expected a decimal position and space-separated bytes")
  unless src.all (· ≤ 255) do
    throw (IO.userError "Byte outside 0–255")
  return (pos, src)

def lineQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  match lineTerminatorSequence src pos with
  | some stop => return toString stop
  | none => return "none"

private def diagnostic (d : Diagnostic) : String := s!"{d.kind.name}:{d.offset}"

def utf8Query (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  let sequence := match utf8Sequence src pos with
    | some (value, width) => s!"{value}:{width}"
    | none => "none"
  let character := match sourceCharacter src pos with
    | .scalar value next => s!"{value}:{next}"
    | .eof => "eof"
    | .error d => diagnostic d
  let validation := match validateUtf8 src pos with
    | none => "ok"
    | some d => diagnostic d
  return s!"{sequence}\t{character}\t{validation}"

private def unitField (value next : Nat) (form : Option EscapeForm) : String :=
  let name := match form with
    | none => "raw"
    | some .fixed => "fixed"
    | some .braced => "braced"
  s!"{value}:{next}:{name}"

def unitQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  let escaped := match unicodeEscape src pos with
    | none => "none"
    | some e => unitField e.value e.next (some e.form)
  let unit (result : UnitResult) := match result with
    | .ok none => "none"
    | .ok (some u) => unitField u.value u.next u.escape
    | .error d => diagnostic d
  return s!"{escaped}\t{unit (identifierStart src pos)}\t{unit (identifierPart src pos)}"

private def readerField {α : Type} (render : α → String) : Except Diagnostic (Option α) → String
  | .ok none => "none"
  | .ok (some hit) => render hit
  | .error d => diagnostic d

private def nameField (n : IdentifierName) : String :=
  let values := String.intercalate "," (n.value.map toString)
  s!"{n.span.start}:{n.span.stop}:{n.fixed.toNat}:{n.braced.toNat}:{values}"

private def wordField (hit : WordHit) : String :=
  let category := match hit.word.category with
    | .reserved => "reserved"
    | .futureReserved => "futureReserved"
    | .contextual => "contextual"
  let kind := hit.word.kind
  let bit (role : Initial.NameRole) := (role.accepts kind).toNat
  let roles := s!"{bit .ordinary}{bit .property}{bit .genericType}"
  s!"{kind.name}:{category}:{roles}:{nameField hit.identifier}"

def namesQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  return String.intercalate "\t" [
    readerField nameField (identifierName src pos),
    readerField nameField (jsxIdentifierName src pos),
    readerField nameField (privateIdentifier src pos),
    readerField wordField (keyword src pos),
    readerField wordField (contextualWord src pos)]

private def numberField (n : NumericLiteral) : String :=
  let sign := match n.exponent with
    | none => "none"
    | some .unsigned => "unsigned"
    | some .plus => "plus"
    | some .minus => "minus"
  s!"{n.stop}:{n.radix.base}:{n.separated.toNat}:{n.fraction.toNat}:{sign}:{n.bigint.toNat}"

def numbersQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  return String.intercalate "\t" [
    readerField numberField (numericLiteral src pos),
    readerField numberField (bigint src pos)]

def scanQuery (fields : List String) : IO String := do
  let dialect :: tag :: rest := fields | throw (IO.userError "Missing mode or lexical goal")
  let some mode := parseMode dialect | throw (IO.userError s!"Unknown mode {dialect}")
  let some goal := parseGoal tag | throw (IO.userError s!"Unknown lexical goal {tag}")
  let (pos, src) ← positionAndBytes rest
  return (Initial.scan src pos goal mode).row

def main (args : List String) : IO Unit := do
  let query ← match args with
    | ["line"] => pure lineQuery
    | ["scan"] => pure scanQuery
    | ["utf8"] => pure utf8Query
    | ["unit"] => pure unitQuery
    | ["names"] => pure namesQuery
    | ["numbers"] => pure numbersQuery
    | _ => throw (IO.userError "Expected line, scan, utf8, unit, names or numbers")
  for line in ← (← IO.getStdin).lines do
    IO.println (← query (line.splitOn " "))
