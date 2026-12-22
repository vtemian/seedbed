import Spec.TypeScript.Lexical.IdentifierUnit
import Spec.TypeScript.Lexical.JsxAttributeString
import Spec.TypeScript.Lexical.JsxText
import Spec.TypeScript.Lexical.KeywordToken
import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Lexical.Punctuator
import Spec.TypeScript.Lexical.RegexpLiteralValid
import Spec.TypeScript.Lexical.Scan
import Spec.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.StringReplay
import Spec.TypeScript.Lexical.StringSpans
import Spec.TypeScript.Lexical.TemplatePiece
import Spec.TypeScript.Lexical.TemplateReplay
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
  | "templateStart" => some .templateStart
  | "templateContinuation" => some .templateContinuation
  | "taggedTemplateContinuation" => some .taggedTemplateContinuation
  | "jsxChild" => some .jsxChild
  | "jsxAttribute" => some .jsxAttribute
  | "jsdocNamepath" => some .jsdocNamepath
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

private def digitField (run : DigitRun) : String := s!"{run.stop}:{run.separated.toNat}"

def digitsQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  let radices : List Radix := [.binary, .octal, .decimal, .hex]
  return String.intercalate "\t" (radices.map fun radix =>
    readerField digitField (digits src pos radix))

def prefixedQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  return String.intercalate "\t" [
    readerField digitField (binaryInteger src pos),
    readerField digitField (octalInteger src pos),
    readerField digitField (hexInteger src pos)]

private def signField : ExponentSign → String
  | .unsigned => "unsigned"
  | .plus => "plus"
  | .minus => "minus"

private def exponentField (e : Exponent) : String :=
  s!"{e.stop}:{e.separated.toNat}:{signField e.sign}"

def decimalQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  let legacy := match legacyInteger src pos with
    | none => "none"
    | some run => s!"{run.stop}:{run.octal.toNat}"
  return String.intercalate "\t" [
    readerField digitField (decimalInteger src pos),
    readerField digitField (fraction src pos),
    readerField exponentField (exponent src pos),
    legacy]

private def numberField (n : NumericLiteral) : String :=
  let sign := (n.exponent.map signField).getD "none"
  s!"{n.stop}:{n.radix.base}:{n.separated.toNat}:{n.fraction.toNat}:{sign}:{n.bigint.toNat}"

def numbersQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  return String.intercalate "\t" [
    readerField numberField (numericLiteral src pos),
    readerField numberField (bigint src pos)]

def stringsQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  match stringLiteral src pos with
  | .ok none => return "none"
  | .error d => return diagnostic d
  | .ok (some s) =>
    let value := s.value
    unless replayString src (s.span.start + 1) (s.span.stop - 1) s.quote == some value do
      throw (IO.userError "String replay changed the decoded value")
    unless s.spans.flatMap (·.bytes src) == s.span.bytes src do
      throw (IO.userError "String spans did not rebuild the literal")
    let flags := s.flags
    let units := String.intercalate "," (value.map toString)
    return s!"{s.span.start}:{s.span.stop}:{s.quote.byte}:" ++
      s!"{flags.fixed.toNat}:{flags.braced.toNat}:{flags.hex.toNat}:{units}"

private def templateField (start stop : Nat) (flags : TemplateFlags) (value : List Nat) : String :=
  let issue := match flags.issue with
    | none => "-"
    | some d => s!"{d.kind.name}@{d.offset}"
  let f := flags.escapes
  let units := String.intercalate "," (value.map toString)
  s!"{start}:{stop}:{f.fixed.toNat}:{f.braced.toNat}:{f.hex.toNat}:{issue}:{units}"

def templatesQuery (fields : List String) : IO String := do
  let part :: bit :: rest := fields | throw (IO.userError "Missing template part or tagged bit")
  unless bit == "0" || bit == "1" do throw (IO.userError "Expected tagged bit 0 or 1")
  let tagged := bit == "1"
  let (pos, src) ← positionAndBytes rest
  if part == "escape" then
    return readerField (fun u => templateField pos u.next (TemplateFlags.plain.add u) (u.units src))
      (templateEscape src pos tagged)
  let read ← match part with
    | "noSubstitution" => pure noSubstitutionTemplate
    | "head" => pure templateHead
    | "middle" => pure templateMiddle
    | "tail" => pure templateTail
    | _ => throw (IO.userError s!"Unknown template part {part}")
  match read src pos tagged with
  | .ok none => return "none"
  | .error d => return diagnostic d
  | .ok (some t) =>
    let value := t.value src
    unless replayTemplate src t.body.start t.body.stop == some value do
      throw (IO.userError "Template replay changed the decoded value")
    unless t.spans.flatMap (·.bytes src) == t.span.bytes src do
      throw (IO.userError "Template spans did not rebuild the literal")
    return templateField t.span.start t.span.stop t.flags value

def regexQuery (fields : List String) : IO String := do
  let rule :: start :: rest := fields | throw (IO.userError "Missing regex rule or origin")
  let some origin := decimal start | throw (IO.userError "Expected a decimal regex origin")
  let (pos, src) ← positionAndBytes rest
  match rule with
  | "literal" =>
    match regexpLiteral src pos with
    | .ok none => return "none"
    | .error d => return diagnostic d
    | .ok (some r) =>
      unless r.spans.flatMap (·.bytes src) == r.span.bytes src do
        throw (IO.userError "Regex spans did not rebuild the literal")
      return s!"{r.span.start}:{r.close}:{r.span.stop}"
  | "body" => return readerField toString ((regexpBody src origin pos).map some)
  | "flags" => return readerField toString ((regexpFlags src pos).map some)
  | "class" => return readerField toString (regexpClass src origin pos)
  | "escape" => return readerField toString (regexpEscape src origin pos)
  | _ => throw (IO.userError s!"Unknown regex rule {rule}")

private def punctuatorField : Option PunctuatorHit → String
  | some (kind, stop) => s!"{kind.name}:{stop}"
  | none => "none"

def jsxQuery (fields : List String) : IO String := do
  let (pos, src) ← positionAndBytes fields
  let span (s : Span) := s!"{s.start}:{s.stop}"
  let child (t : JsxText) := s!"{span t.span}:{t.allWhiteSpaces.toNat}"
  return String.intercalate "\t" [
    punctuatorField (jsxDelimiter src pos),
    readerField span (jsxAttributeString src pos),
    readerField child (jsxText src pos)]

private def punctuationRow (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) : String :=
  let endField (p : Option Nat) := (p.map toString).getD "none"
  String.intercalate "\t" [
    punctuatorField (punctuator src pos mode),
    punctuatorField (contextualPunctuator src pos goal mode),
    endField (optionalChainPunctuator src pos),
    punctuatorField (divisionPunctuator src pos),
    endField (typeOpen src pos mode),
    endField (typeClose src pos),
    punctuatorField (typePrefix src pos)]

def scanQuery (punctuation : Bool) (fields : List String) : IO String := do
  let dialect :: tag :: rest := fields | throw (IO.userError "Missing mode or lexical goal")
  let some mode := parseMode dialect | throw (IO.userError s!"Unknown mode {dialect}")
  let some goal := parseGoal tag | throw (IO.userError s!"Unknown lexical goal {tag}")
  let (pos, src) ← positionAndBytes rest
  if punctuation then return punctuationRow src pos goal mode
  return (Initial.scan src pos goal mode).row

def main (args : List String) : IO Unit := do
  let query ← match args with
    | ["line"] => pure lineQuery
    | ["scan"] => pure (scanQuery false)
    | ["punct"] => pure (scanQuery true)
    | ["utf8"] => pure utf8Query
    | ["unit"] => pure unitQuery
    | ["names"] => pure namesQuery
    | ["digits"] => pure digitsQuery
    | ["prefixed"] => pure prefixedQuery
    | ["decimal"] => pure decimalQuery
    | ["numbers"] => pure numbersQuery
    | ["strings"] => pure stringsQuery
    | ["templates"] => pure templatesQuery
    | ["jsx"] => pure jsxQuery
    | ["regex"] => pure regexQuery
    | _ => throw (IO.userError
        "Expected line, scan, punct, utf8, unit, names, digits, prefixed, decimal, numbers, strings, templates, jsx or regex")
  for line in ← (← IO.getStdin).lines do
    IO.println (← query (line.splitOn " "))
