import Spec.TypeScript.Inventory
import Spec.TypeScript.Lexical.JsxAttributeString
import Spec.TypeScript.Lexical.JsxText
import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.Punctuator
import Spec.TypeScript.Lexical.RegexpLiteral
import Spec.TypeScript.Lexical.StringLiteral
import Spec.TypeScript.Lexical.TemplatePiece
import Spec.TypeScript.Lexical.Trivia

namespace Spec.TypeScript

private def punctuationBytes (label : String) : Source :=
  (punctuatorRows.lookup label).getD []

private def sampleLookahead : Rule → String → Source
  | .conflict_marker, _ => [32]
  | .type_open, label | .type_close, label | .type_prefix, label => (punctuationBytes label).drop 1
  | .regexp_body, _ => [47]
  | .jsx_text, _ => [123]
  | _, _ => []

structure LexicalBody where
  rule : Rule
  run : Source → Nat → Option (Alternative rule × Nat)
  samples : List (Alternative rule × Source)
  valid : samples.all (fun (label, src) =>
    !src.isEmpty && run (src ++ sampleLookahead rule label.val) 0 == some (label, src.length)) = true

private def characterCase (src : Source) (pos : Nat) :
    Option (Alternative .source_character × Nat) :=
  match sourceCharacter src pos with
  | .scalar _ next => some (⟨"scalar", by decide⟩, next)
  | .eof | .error _ => none

private def sequenceCase (src : Source) (pos : Nat) :
    Option (Alternative .utf8_sequence × Nat) := do
  let (_, width) ← utf8Sequence src pos
  let label : Alternative .utf8_sequence ← match width with
    | 1 => some ⟨"ascii", by decide⟩
    | 2 => some ⟨"two_byte", by decide⟩
    | 3 => some ⟨"three_byte", by decide⟩
    | 4 => some ⟨"four_byte", by decide⟩
    | _ => none
  return (label, pos + width)

private def sequenceSamples : List (Alternative .utf8_sequence × Source) :=
  [(⟨"ascii", by decide⟩, [0]),
   (⟨"two_byte", by decide⟩, [0xC2, 0x80]),
   (⟨"three_byte", by decide⟩, [0xE2, 0x80, 0xA8]),
   (⟨"four_byte", by decide⟩, [0xF4, 0x8F, 0xBF, 0xBF])]

private def startCase (src : Source) (pos : Nat) :
    Option (Alternative .source_start × Nat) :=
  match sourceStart src pos with
  | .ok (some ⟨.space, span⟩) => some (⟨"bom", by decide⟩, span.stop)
  | .ok (some ⟨.hashbang, span⟩) => some (⟨"hashbang", by decide⟩, span.stop)
  | _ => none

private def spaceCase (src : Source) (pos : Nat) :
    Option (Alternative .white_space × Nat) := do
  let stop ← whiteSpace src pos
  let label : Alternative .white_space :=
    if stop = pos + 1 then ⟨"ascii", by decide⟩ else ⟨"unicode", by decide⟩
  return (label, stop)

private def patternsFor {α : Type} (r : Rule) (owner : Nat) (rows : List (String × α))
    (bytes : α → Source) (h : r.alts = group owner .both (rows.map Prod.fst)) :
    List (Alternative r × Source) :=
  rows.attach.map fun p =>
    (⟨p.val.1, by
      simp only [h, group, List.map_map]
      exact List.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩, bytes p.val.2)

private def singles := patternsFor .line_terminator 7 lineTerminatorCodes Lexical.utf8 rfl

private def sequences := patternsFor .line_terminator_sequence 7 lineTerminators id rfl

private def continuations := patternsFor .line_continuation 10 lineTerminators (92 :: ·) rfl

private def markers := patternsFor .conflict_marker 7
  [("start", 60), ("base", 124), ("separator", 61), ("end", 62)] (List.replicate 7) rfl

private def patternCase {r : Rule} (patterns : List (Alternative r × Source))
    (read : Source → Nat → Option Nat) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let stop ← read src pos
  let (label, _) ← patterns.find? fun p => matchBytes src pos p.2 == some stop
  return (label, stop)

private def singleLineCase (src : Source) (pos : Nat) :
    Option (Alternative .single_line_comment × Nat) := do
  let some ⟨.lineComment, span⟩ := singleLineComment src pos | none
  return (⟨"slashes", by decide⟩, span.stop)

private def multiLineCase (src : Source) (pos : Nat) :
    Option (Alternative .multi_line_comment × Nat) := do
  let .ok (some ⟨.blockComment _, span⟩) := multiLineComment src pos | none
  return (⟨"block", by decide⟩, span.stop)

private def triviaCase (src : Source) (pos : Nat) : Option (Alternative .trivia × Nat) := do
  let .ok (some t) := Initial.triviaStep src pos | none
  let label : Alternative .trivia := match t.kind with
    | .space => ⟨"white_space", by decide⟩
    | .lineTerminator => ⟨"line_terminator", by decide⟩
    | .lineComment => ⟨"single_line_comment", by decide⟩
    | .blockComment _ => ⟨"multi_line_comment", by decide⟩
    | .hashbang => ⟨"hashbang", by decide⟩
  return (label, t.span.stop)

private def triviaSamples : List (Alternative .trivia × Source) :=
  [(⟨"white_space", by decide⟩, [9, 0xC2, 0x85, 32]),
   (⟨"line_terminator", by decide⟩, [13, 10]),
   (⟨"single_line_comment", by decide⟩, [47, 47, 120]),
   (⟨"multi_line_comment", by decide⟩, [47, 42, 10, 42, 47]),
   (⟨"hashbang", by decide⟩, [35, 33, 120])]

private def escapeCase (src : Source) (pos : Nat) :
    Option (Alternative .unicode_escape × Nat) := do
  let e ← unicodeEscape src pos
  let label : Alternative .unicode_escape := match e.form with
    | .fixed => ⟨"fixed", by decide⟩
    | .braced => ⟨"braced", by decide⟩
  return (label, e.next)

private def unitCase {r : Rule} (read : Source → Nat → UnitResult) (raw escaped : Alternative r)
    (src : Source) (pos : Nat) : Option (Alternative r × Nat) := do
  let .ok (some u) := read src pos | none
  return (if u.escape.isSome then escaped else raw, u.next)

private def nameCase {r : Rule} (read : Source → Nat → NameResult)
    (label : IdentifierName → Alternative r) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let .ok (some name) := read src pos | none
  return (label name, name.span.stop)

private def jsxLabel (name : IdentifierName) : Alternative .jsx_identifier :=
  if name.value.contains 45 then ⟨"hyphenated", by decide⟩ else ⟨"plain", by decide⟩

private def jsxTextCase (src : Source) (pos : Nat) :
    Option (Alternative .jsx_text × Nat) := do
  let .ok (some t) := jsxText src pos | none
  if t.allWhiteSpaces then return (⟨"multiline_space", by decide⟩, t.span.stop)
  return (⟨"text", by decide⟩, t.span.stop)

private def jsxAttributeCase (src : Source) (pos : Nat) :
    Option (Alternative .jsx_attribute_string × Nat) := do
  let .ok (some span) := jsxAttributeString src pos | none
  match src[pos]? with
  | some 39 => return (⟨"single", by decide⟩, span.stop)
  | some 34 => return (⟨"double", by decide⟩, span.stop)
  | _ => none

private def jsxDelimiterCase (src : Source) (pos : Nat) :
    Option (Alternative .jsx_delimiter × Nat) := do
  let (kind, stop) ← jsxDelimiter src pos
  let label ← Rule.jsx_delimiter.choices.find? fun a => a.val == punctuatorLabel kind
  return (label, stop)

private def wordCase {r : Rule} (read : Source → Nat → WordResult) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let .ok (some hit) := read src pos | none
  let label ← r.choices.find? fun a => a.val == hit.word.text
  return (label, hit.identifier.span.stop)

private def wordSamples (r : Rule) : List (Alternative r × Source) :=
  r.choices.map fun a => (a, Lexical.utf8_text a.val)

private def digitCase {r : Rule} (read : Source → Nat → Except Diagnostic (Option DigitRun))
    (label : Source → Nat → DigitRun → Alternative r) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let .ok (some run) := read src pos | none
  return (label src pos run, run.stop)

private def exponentCase (src : Source) (pos : Nat) : Option (Alternative .exponent × Nat) := do
  let .ok (some e) := exponent src pos | none
  let label : Alternative .exponent := match e.sign with
    | .unsigned => ⟨"unsigned", by decide⟩
    | .plus => ⟨"plus", by decide⟩
    | .minus => ⟨"minus", by decide⟩
  return (label, e.stop)

private def legacyCase (src : Source) (pos : Nat) : Option (Alternative .legacy_integer × Nat) := do
  let run ← legacyInteger src pos
  let label : Alternative .legacy_integer :=
    if run.octal then ⟨"octal", by decide⟩ else ⟨"decimal", by decide⟩
  return (label, run.stop)

private def numberCase {r : Rule} (read : Source → Nat → NumericResult) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let .ok (some n) := read src pos | none
  let kind :=
    if r = .numeric_literal ∧ n.bigint then "bigint"
    else if src[pos]? = some 46 then "leading_dot"
    else match n.radix with
      | .binary => "binary"
      | .octal => "octal"
      | .decimal => "decimal"
      | .hex => "hex"
  let label ← r.choices.find? fun a => a.val == kind
  return (label, n.stop)

private def legacyEscapeCase (src : Source) (pos : Nat) :
    Option (Alternative .legacy_escape × Nat) := do
  let e ← legacyEscape src pos
  let label : Alternative .legacy_escape := match e.kind with
    | .octal => ⟨"octal", by decide⟩
    | .nonOctalDecimal => ⟨"non_octal_decimal", by decide⟩
  return (label, e.next)

private def hexEscapeCase (src : Source) (pos : Nat) : Option (Alternative .hex_escape × Nat) := do
  let .ok (some u) := hexEscape src pos | none
  return (⟨"two_digits", by decide⟩, u.next)

private def escapeSequenceCase (src : Source) (pos : Nat) :
    Option (Alternative .escape_sequence × Nat) := do
  let .ok (some u) := escapeSequence src pos | none
  let label : Alternative .escape_sequence ← match u.kind with
    | .raw => none
    | .simple => some ⟨"simple", by decide⟩
    | .identity => some ⟨"identity", by decide⟩
    | .hex => some ⟨"hex", by decide⟩
    | .fixed => some ⟨"fixed", by decide⟩
    | .braced => some ⟨"braced", by decide⟩
    | .continuation => some ⟨"continuation", by decide⟩
  return (label, u.next)

private def stringCharacterCase (src : Source) (pos : Nat) :
    Option (Alternative .string_character × Nat) := do
  let .ok (some u) := stringCharacter src pos .double | none
  let label : Alternative .string_character := match u.kind with
    | .raw => ⟨"raw", by decide⟩
    | .continuation => ⟨"continuation", by decide⟩
    | _ => ⟨"escaped", by decide⟩
  return (label, u.next)

private def stringLiteralCase (src : Source) (pos : Nat) :
    Option (Alternative .string_literal × Nat) := do
  let .ok (some s) := stringLiteral src pos | none
  let label : Alternative .string_literal := match s.quote with
    | .single => ⟨"single", by decide⟩
    | .double => ⟨"double", by decide⟩
  return (label, s.span.stop)

private def punctuationSamples (r : Rule) : List (Alternative r × Source) :=
  r.choices.map fun a =>
    let bytes := punctuationBytes a.val
    (a, if (sampleLookahead r a.val).isEmpty then bytes else bytes.take 1)

private def punctuationCase {r : Rule} (read : Source → Nat → Option Nat) (src : Source)
    (pos : Nat) : Option (Alternative r × Nat) := do
  let stop ← read src pos
  let (whole, _) ← punctuator src pos .tsx
  let label ← r.choices.find? fun a => a.val == punctuatorLabel whole
  return (label, stop)

private def regexpCase {r : Rule} (label : Alternative r) (read : Source → Nat → RegexpStepResult)
    (src : Source) (pos : Nat) : Option (Alternative r × Nat) := do
  let .ok (some stop) := read src pos | none
  if pos < stop then some (label, stop) else none

private def regexpLiteralCase (src : Source) (pos : Nat) :
    Option (Alternative .regexp_literal × Nat) := do
  let .ok (some lit) := regexpLiteral src pos | none
  let label : Alternative .regexp_literal :=
    if lit.span.stop = lit.close + 1 then ⟨"bare", by decide⟩ else ⟨"flagged", by decide⟩
  return (label, lit.span.stop)

private def templateEscapeCase (src : Source) (pos : Nat) :
    Option (Alternative .template_escape × Nat) := do
  let .ok (some u) := templateEscape src pos true | none
  let label : Alternative .template_escape ← match u with
    | .invalid _ _ => some ⟨"invalid", by decide⟩
    | .decoded ch => match ch.kind with
      | .raw => none
      | .simple => some ⟨"simple", by decide⟩
      | .identity => some ⟨"identity", by decide⟩
      | .hex => some ⟨"hex", by decide⟩
      | .fixed => some ⟨"fixed", by decide⟩
      | .braced => some ⟨"braced", by decide⟩
      | .continuation => some ⟨"continuation", by decide⟩
  return (label, u.next)

private def templateCase {r : Rule} (read : Source → Nat → Bool → TemplateLiteralResult)
    (src : Source) (pos : Nat) : Option (Alternative r × Nat) := do
  let .ok (some t) := read src pos true | none
  let kind := if t.flags.issue.isSome then "invalid_escape" else "valid"
  let label ← r.choices.find? fun a => a.val == kind
  return (label, t.span.stop)

def lexicalBodies : List LexicalBody :=
  [⟨.source_character, characterCase, [(⟨"scalar", by decide⟩, [0xEF, 0xBB, 0xBF])],
      by decide +kernel⟩,
   ⟨.utf8_sequence, sequenceCase, sequenceSamples, by decide +kernel⟩,
   ⟨.source_start, startCase,
     [(⟨"bom", by decide⟩, Lexical.utf8 0xFEFF),
      (⟨"hashbang", by decide⟩, [35, 33, 0xC2, 0x85, 120])], by decide +kernel⟩,
   ⟨.white_space, spaceCase,
     [(⟨"ascii", by decide⟩, [9]), (⟨"unicode", by decide⟩, Lexical.utf8 0x200B)], by decide +kernel⟩,
   ⟨.line_terminator, patternCase singles lineTerminator, singles, by decide +kernel⟩,
   ⟨.line_terminator_sequence, patternCase sequences lineTerminatorSequence, sequences, by decide +kernel⟩,
   ⟨.conflict_marker, patternCase markers conflictMarker, markers, by decide +kernel⟩,
   ⟨.single_line_comment, singleLineCase,
     [(⟨"slashes", by decide⟩, [47, 47, 0, 0xC2, 0x85, 120])], by decide +kernel⟩,
   ⟨.multi_line_comment, multiLineCase,
     [(⟨"block", by decide⟩, [47, 42, 13, 10, 42, 47])], by decide +kernel⟩,
   ⟨.trivia, triviaCase, triviaSamples, by decide +kernel⟩,
   ⟨.unicode_escape, escapeCase,
     [(⟨"fixed", by decide⟩, Lexical.utf8_text "\\u0061"),
      (⟨"braced", by decide⟩, Lexical.utf8_text "\\u{10FFFF}")], by decide +kernel⟩,
   ⟨.identifier_start, unitCase identifierStart ⟨"raw", by decide⟩ ⟨"escaped", by decide⟩,
     [(⟨"raw", by decide⟩, Lexical.utf8 0x10400),
      (⟨"escaped", by decide⟩, Lexical.utf8_text "\\u0024")], by decide +kernel⟩,
   ⟨.identifier_part, unitCase identifierPart ⟨"raw", by decide⟩ ⟨"escaped", by decide⟩,
     [(⟨"raw", by decide⟩, Lexical.utf8 0x301),
      (⟨"escaped", by decide⟩, Lexical.utf8_text "\\u{200D}")], by decide +kernel⟩,
   ⟨.identifier_name, nameCase identifierName (fun _ => ⟨"sequence", by decide⟩),
     [(⟨"sequence", by decide⟩, Lexical.utf8_text "\\u0061b\\u{63}")], by decide +kernel⟩,
   ⟨.private_identifier, nameCase privateIdentifier (fun _ => ⟨"hash", by decide⟩),
     [(⟨"hash", by decide⟩, Lexical.utf8_text "#𐐀0")], by decide +kernel⟩,
   ⟨.jsx_identifier, nameCase jsxIdentifierName jsxLabel,
     [(⟨"plain", by decide⟩, Lexical.utf8_text "if"),
      (⟨"hyphenated", by decide⟩, Lexical.utf8_text "data-id")], by decide +kernel⟩,
   ⟨.jsx_text, jsxTextCase,
     [(⟨"text", by decide⟩, Lexical.utf8_text " // &amp; 🍐"),
      (⟨"multiline_space", by decide⟩, Lexical.utf8_text " \r\n\t")], by decide +kernel⟩,
   ⟨.jsx_attribute_string, jsxAttributeCase,
     [(⟨"single", by decide⟩, Lexical.utf8_text "'\\u{41}'"),
      (⟨"double", by decide⟩, Lexical.utf8_text "\"&amp;\n\"")], by decide +kernel⟩,
   ⟨.jsx_delimiter, jsxDelimiterCase,
     [(⟨"less_slash", by decide⟩, [60, 47]), (⟨"less", by decide⟩, [60]),
      (⟨"left_brace", by decide⟩, [123])], by decide +kernel⟩,
   ⟨.keyword, wordCase keyword, wordSamples .keyword, by decide +kernel⟩,
   ⟨.contextual_word, wordCase contextualWord, wordSamples .contextual_word, by decide +kernel⟩,
   ⟨.digits, digitCase (fun src pos => digits src pos .decimal) (fun _ _ d =>
       if d.separated then ⟨"separated", by decide⟩ else ⟨"plain", by decide⟩),
     [(⟨"plain", by decide⟩, Lexical.utf8_text "123"),
      (⟨"separated", by decide⟩, Lexical.utf8_text "1_2")], by decide +kernel⟩,
   ⟨.decimal_integer, digitCase decimalInteger (fun src pos _ =>
       if src[pos]? = some 48 then ⟨"zero", by decide⟩ else ⟨"nonzero", by decide⟩),
     [(⟨"zero", by decide⟩, Lexical.utf8_text "0"),
      (⟨"nonzero", by decide⟩, Lexical.utf8_text "12_3")], by decide +kernel⟩,
   ⟨.fraction, digitCase fraction (fun _ pos d =>
       if d.stop = pos + 1 then ⟨"dot", by decide⟩ else ⟨"digits", by decide⟩),
     [(⟨"dot", by decide⟩, Lexical.utf8_text "."),
      (⟨"digits", by decide⟩, Lexical.utf8_text ".25")], by decide +kernel⟩,
   ⟨.exponent, exponentCase,
     [(⟨"unsigned", by decide⟩, Lexical.utf8_text "e2"),
      (⟨"plus", by decide⟩, Lexical.utf8_text "E+3"),
      (⟨"minus", by decide⟩, Lexical.utf8_text "e-1_2")], by decide +kernel⟩,
   ⟨.binary_integer, digitCase binaryInteger (fun _ _ _ => ⟨"prefix", by decide⟩),
     [(⟨"prefix", by decide⟩, Lexical.utf8_text "0B10")], by decide +kernel⟩,
   ⟨.octal_integer, digitCase octalInteger (fun _ _ _ => ⟨"prefix", by decide⟩),
     [(⟨"prefix", by decide⟩, Lexical.utf8_text "0o7")], by decide +kernel⟩,
   ⟨.hex_integer, digitCase hexInteger (fun _ _ _ => ⟨"prefix", by decide⟩),
     [(⟨"prefix", by decide⟩, Lexical.utf8_text "0xAB_CD")], by decide +kernel⟩,
   ⟨.legacy_integer, legacyCase,
     [(⟨"octal", by decide⟩, Lexical.utf8_text "077"),
      (⟨"decimal", by decide⟩, Lexical.utf8_text "08")], by decide +kernel⟩,
   ⟨.bigint, numberCase bigint,
     [(⟨"decimal", by decide⟩, Lexical.utf8_text "12n"),
      (⟨"binary", by decide⟩, Lexical.utf8_text "0b1n"),
      (⟨"octal", by decide⟩, Lexical.utf8_text "0O7n"),
      (⟨"hex", by decide⟩, Lexical.utf8_text "0xAB_CDn")], by decide +kernel⟩,
   ⟨.numeric_literal, numberCase numericLiteral,
     [(⟨"decimal", by decide⟩, Lexical.utf8_text "1.e2"),
      (⟨"leading_dot", by decide⟩, Lexical.utf8_text ".5"),
      (⟨"binary", by decide⟩, Lexical.utf8_text "0b10"),
      (⟨"octal", by decide⟩, Lexical.utf8_text "0o7"),
      (⟨"hex", by decide⟩, Lexical.utf8_text "0Xff"),
      (⟨"bigint", by decide⟩, Lexical.utf8_text "0x10n")], by decide +kernel⟩,
   ⟨.line_continuation, patternCase continuations lineContinuation, continuations, by decide +kernel⟩,
   ⟨.legacy_escape, legacyEscapeCase,
     [(⟨"octal", by decide⟩, Lexical.utf8_text "\\377"),
      (⟨"non_octal_decimal", by decide⟩, Lexical.utf8_text "\\8")], by decide +kernel⟩,
   ⟨.hex_escape, hexEscapeCase, [(⟨"two_digits", by decide⟩, Lexical.utf8_text "\\xFF")],
      by decide +kernel⟩,
   ⟨.escape_sequence, escapeSequenceCase,
     [(⟨"simple", by decide⟩, Lexical.utf8_text "\\0"),
      (⟨"identity", by decide⟩, Lexical.utf8_text "\\q"),
      (⟨"hex", by decide⟩, Lexical.utf8_text "\\x61"),
      (⟨"fixed", by decide⟩, Lexical.utf8_text "\\uD800"),
      (⟨"braced", by decide⟩, Lexical.utf8_text "\\u{1F350}"),
      (⟨"continuation", by decide⟩, [92, 13, 10])], by decide +kernel⟩,
   ⟨.string_character, stringCharacterCase,
     [(⟨"raw", by decide⟩, [0]),
      (⟨"escaped", by decide⟩, [92, 34]),
      (⟨"continuation", by decide⟩, 92 :: Lexical.utf8 0x2028)], by decide +kernel⟩,
   ⟨.string_literal, stringLiteralCase,
     [(⟨"single", by decide⟩, Lexical.utf8_text "'a\\'b'"),
      (⟨"double", by decide⟩, Lexical.utf8_text "\"\\uDFFF\"")], by decide +kernel⟩,
   ⟨.punctuator, punctuationCase (fun src pos => (punctuator src pos .tsx).map Prod.snd),
     punctuationSamples .punctuator, by decide +kernel⟩,
   ⟨.optional_chain_punctuator, punctuationCase optionalChainPunctuator,
     punctuationSamples .optional_chain_punctuator, by decide +kernel⟩,
   ⟨.division_punctuator, punctuationCase (fun src pos => (divisionPunctuator src pos).map Prod.snd),
     punctuationSamples .division_punctuator, by decide +kernel⟩,
   ⟨.type_open, punctuationCase (fun src pos => typeOpen src pos .tsx),
     punctuationSamples .type_open, by decide +kernel⟩,
   ⟨.type_close, punctuationCase typeClose, punctuationSamples .type_close, by decide +kernel⟩,
   ⟨.type_prefix, punctuationCase (fun src pos => (typePrefix src pos).map Prod.snd),
     punctuationSamples .type_prefix, by decide +kernel⟩,
   ⟨.regexp_escape, regexpCase ⟨"character", by decide⟩ (fun src pos => regexpEscape src pos pos),
     [(⟨"character", by decide⟩, Lexical.utf8_text "\\🍐")], by decide +kernel⟩,
   ⟨.regexp_class, regexpCase ⟨"brackets", by decide⟩ (fun src pos => regexpClass src pos pos),
     [(⟨"brackets", by decide⟩, Lexical.utf8_text "[\\]/]")], by decide +kernel⟩,
   ⟨.regexp_body, regexpCase ⟨"sequence", by decide⟩ (fun src pos => (regexpBody src pos pos).map some),
     [(⟨"sequence", by decide⟩, Lexical.utf8_text "a[/]\\/")], by decide +kernel⟩,
   ⟨.regexp_flags, regexpCase ⟨"identifier_parts", by decide⟩ (fun src pos => (regexpFlags src pos).map some),
     [(⟨"identifier_parts", by decide⟩, Lexical.utf8_text "g0π")], by decide +kernel⟩,
   ⟨.regexp_literal, regexpLiteralCase,
     [(⟨"bare", by decide⟩, Lexical.utf8_text "/=x/"),
      (⟨"flagged", by decide⟩, Lexical.utf8_text "/[/]/gi")], by decide +kernel⟩,
   ⟨.template_escape, templateEscapeCase,
     [(⟨"simple", by decide⟩, Lexical.utf8_text "\\n"),
      (⟨"identity", by decide⟩, Lexical.utf8_text "\\`"),
      (⟨"hex", by decide⟩, Lexical.utf8_text "\\x61"),
      (⟨"fixed", by decide⟩, Lexical.utf8_text "\\uD800"),
      (⟨"braced", by decide⟩, Lexical.utf8_text "\\u{1F350}"),
      (⟨"continuation", by decide⟩, [92, 13, 10]),
      (⟨"invalid", by decide⟩, Lexical.utf8_text "\\u{110000}")], by decide +kernel⟩,
   ⟨.no_substitution_template, templateCase noSubstitutionTemplate,
     [(⟨"valid", by decide⟩, Lexical.utf8_text "`\\${a}`"),
      (⟨"invalid_escape", by decide⟩, Lexical.utf8_text "`\\377`")], by decide +kernel⟩,
   ⟨.template_head, templateCase templateHead,
     [(⟨"valid", by decide⟩, Lexical.utf8_text "`\\u0061${"),
      (⟨"invalid_escape", by decide⟩, Lexical.utf8_text "`\\x1${")], by decide +kernel⟩,
   ⟨.template_middle, templateCase templateMiddle,
     [(⟨"valid", by decide⟩, Lexical.utf8_text "}\r\n${"),
      (⟨"invalid_escape", by decide⟩, Lexical.utf8_text "}\\8${")], by decide +kernel⟩,
   ⟨.template_tail, templateCase templateTail,
     [(⟨"valid", by decide⟩, Lexical.utf8_text "}🍐`"),
      (⟨"invalid_escape", by decide⟩, Lexical.utf8_text "}\\u{}`")], by decide +kernel⟩]

def lexicalAlternatives : List (Rule × String) :=
  lexicalBodies.flatMap fun b => b.samples.map fun p => (b.rule, p.1.val)

theorem lexicalAlternatives_unique : lexicalAlternatives.Nodup := by decide +kernel

example : (patternCase singles lineTerminator [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) =
    some ("cr", 2) := by decide +kernel
example : (patternCase sequences lineTerminatorSequence [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) =
    some ("crlf", 3) := by decide +kernel

example : lexicalBodies.all (fun b => b.samples.all (fun (label, src) =>
    let bytes := src ++ sampleLookahead b.rule label.val ++ Lexical.utf8 0x2028
    let hit := b.run (0xFF :: bytes) 1
    if b.rule = .source_start ∨ (b.rule = .trivia ∧ label.val = "hashbang") then hit.isNone
    else if b.rule = .conflict_marker then hit.isNone && b.run (10 :: bytes) 1 == some (label, 8)
    else hit == some (label, 1 + src.length))) = true :=
  by decide +kernel

example : startCase [32] 0 = none ∧ startCase [0xEF, 0xBB, 0xBF, 35, 33] 3 = none :=
  by decide +kernel

example : sequenceCase [0, 0xC2] 1 = none ∧ characterCase [0] 1 = none := by decide +kernel

example : singleLineCase [47, 42, 42, 47] 0 = none ∧ multiLineCase [47, 47] 0 = none ∧
    multiLineCase [47, 42, 47] 0 = none := by decide +kernel

example : triviaCase (List.replicate 7 60 ++ [32]) 0 = none ∧
    triviaCase [10, 35, 33] 1 = none ∧ triviaCase [47, 42, 47] 0 = none := by decide +kernel

end Spec.TypeScript
