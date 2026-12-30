import Proofs.TypeScript.Check.Preservation
import Proofs.TypeScript.Check.Total
import Proofs.TypeScript.Check.Visibility
import Proofs.TypeScript.Check.FullChoiceParameterCheck
import Proofs.TypeScript.Check.FullChoiceReceiverCheck
import Proofs.TypeScript.Check.FullChoiceParameterProperty
import Proofs.TypeScript.Check.FullChoiceAccessorCheck
import Proofs.TypeScript.Check.FullChoiceModifierCheck
import Proofs.TypeScript.Check.FullChoiceMemberModifier
import Proofs.TypeScript.Check.FullChoiceModulePlacement
import Proofs.TypeScript.Check.FullChoiceAmbientCheck
import Proofs.TypeScript.Check.FullChoiceNamespaceCheck
import Proofs.TypeScript.Check.FullChoiceDynamicName
import Proofs.TypeScript.Check.FullChoiceFormCheck
import Proofs.TypeScript.Check.FullChoiceImportClauseCheck
import Proofs.TypeScript.Check.FullChoiceImportArgument
import Proofs.TypeScript.Check.FullChoiceClassPrivate
import Proofs.TypeScript.Check.FullChoiceAmbientModuleCheck
import Proofs.TypeScript.Check.FullChoiceAttributeCheck
import Proofs.TypeScript.Check.FullChoiceConstructorCheck
import Proofs.TypeScript.Check.FullChoiceMethodCheck
import Proofs.TypeScript.Check.FullChoiceGeneratorCheck
import Proofs.TypeScript.Parser.FullCheckRead
import Proofs.TypeScript.Lexical.Decimal
import Proofs.TypeScript.Lexical.Digits
import Proofs.TypeScript.Lexical.Escape
import Proofs.TypeScript.Lexical.Exponent
import Proofs.TypeScript.Lexical.IdentifierClass
import Proofs.TypeScript.Lexical.IdentifierUnit
import Proofs.TypeScript.Lexical.JsxBoundary
import Proofs.TypeScript.Lexical.JsxText
import Proofs.TypeScript.Lexical.Keyword
import Proofs.TypeScript.Lexical.LegacyEscape
import Proofs.TypeScript.Lexical.LegacyInteger
import Proofs.TypeScript.Lexical.LineContinuation
import Proofs.TypeScript.Lexical.Name
import Proofs.TypeScript.Lexical.NumericLiteral
import Proofs.TypeScript.Lexical.PrefixedInteger
import Proofs.TypeScript.Lexical.Punctuator
import Proofs.TypeScript.Lexical.PunctuatorContext
import Proofs.TypeScript.Lexical.RegexpBody
import Proofs.TypeScript.Lexical.RegexpClass
import Proofs.TypeScript.Lexical.RegexpFlags
import Proofs.TypeScript.Lexical.RegexpLiteral
import Proofs.TypeScript.Lexical.RegexpText
import Proofs.TypeScript.Lexical.Resume
import Proofs.TypeScript.Lexical.Replay
import Proofs.TypeScript.Lexical.ScanBreak
import Proofs.TypeScript.Lexical.ScanConflict
import Proofs.TypeScript.Lexical.ScanEnd
import Proofs.TypeScript.Lexical.ScanSpace
import Proofs.TypeScript.Lexical.ScanTerminator
import Proofs.TypeScript.Lexical.Start
import Proofs.TypeScript.Lexical.StringCharacter
import Proofs.TypeScript.Lexical.StringEscape
import Proofs.TypeScript.Lexical.StringHex
import Proofs.TypeScript.Lexical.StringLiteral
import Proofs.TypeScript.Lexical.StringReplay
import Proofs.TypeScript.Lexical.TemplateEscape
import Proofs.TypeScript.Lexical.TemplateLiteral
import Proofs.TypeScript.Lexical.TemplatePiece
import Proofs.TypeScript.Lexical.TemplateReplay
import Proofs.TypeScript.Lexical.TemplateStep
import Proofs.TypeScript.Lexical.Validate
import Proofs.TypeScript.Obligations
import Proofs.TypeScript.RecursiveObligations
import Proofs.TypeScript.RecursiveCoverage
import Proofs.TypeScript.Parser.Adjacent
import Proofs.TypeScript.Parser.Annotation
import Proofs.TypeScript.Parser.ArrowHead
import Proofs.TypeScript.Parser.CallHead
import Proofs.TypeScript.Parser.Cut
import Proofs.TypeScript.Parser.Encoding
import Proofs.TypeScript.Parser.Dispatch
import Proofs.TypeScript.Parser.Driver
import Proofs.TypeScript.Parser.DriverReady
import Proofs.TypeScript.Parser.FullFileFirst
import Proofs.TypeScript.Parser.FullFileName
import Proofs.TypeScript.JavaScript.Annotation
import Proofs.TypeScript.JavaScript.Checked
import Proofs.TypeScript.JavaScript.Driver
import Proofs.TypeScript.JavaScript.File
import Proofs.TypeScript.JavaScript.FileKind
import Proofs.TypeScript.JavaScript.ModuleSyntax
import Proofs.TypeScript.Parser.FullPragma
import Proofs.TypeScript.Parser.FullFileModule
import Proofs.TypeScript.Parser.FullFileReadSelected
import Proofs.TypeScript.Parser.FullFileChoices
import Proofs.TypeScript.Parser.FullPragmaEntry
import Proofs.TypeScript.Parser.FullSourceFile
import Proofs.TypeScript.Parser.FullSourceDepth
import Proofs.TypeScript.Parser.FullKeyView
import Proofs.TypeScript.Parser.StageNegative
import Proofs.TypeScript.Parser.StageChoice
import Proofs.TypeScript.Parser.Expressions
import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.FullPrimitive
import Proofs.TypeScript.Parser.FullModifierList
import Proofs.TypeScript.Parser.FullNamedList
import Proofs.TypeScript.Parser.FullModuleChoice
import Proofs.TypeScript.Parser.FullImportClause
import Proofs.TypeScript.Parser.FullEntity
import Proofs.TypeScript.Parser.FullSpecifier
import Proofs.TypeScript.Parser.FullJsxMember
import Proofs.TypeScript.Parser.FullJsxTag
import Proofs.TypeScript.Parser.FullJsxClosing
import Proofs.TypeScript.Parser.FullJump
import Proofs.TypeScript.Parser.FullExportNamespace
import Proofs.TypeScript.Parser.FullModifierWord
import Proofs.TypeScript.Parser.FullQualified
import Proofs.TypeScript.Parser.FullJsxDelimiter
import Proofs.TypeScript.Parser.FullJsxWord
import Proofs.TypeScript.Parser.FullJsxAttributeName
import Proofs.TypeScript.Parser.FullUnsignedType
import Proofs.TypeScript.Parser.FullSigned
import Proofs.TypeScript.Parser.FullJsdocPath
import Proofs.TypeScript.Parser.FullNamespaceWord
import Proofs.TypeScript.Parser.FullExportName
import Proofs.TypeScript.Parser.FullSegment
import Proofs.TypeScript.Parser.FullSingleParam
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullAutomatic
import Proofs.TypeScript.Parser.FullTerminator
import Proofs.TypeScript.Parser.FullTermSites
import Proofs.TypeScript.Parser.FullPunctuation
import Proofs.TypeScript.Parser.FullAssignmentOp
import Proofs.TypeScript.Parser.FullLeaves
import Proofs.TypeScript.Parser.FullLiteral
import Proofs.TypeScript.Parser.FullHeads
import Proofs.TypeScript.Parser.FullMeta
import Proofs.TypeScript.Parser.File
import Proofs.TypeScript.Parser.Look
import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.ParameterList
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.ParseCorrect
import Proofs.TypeScript.Parser.PlainKeywords
import Proofs.TypeScript.Parser.PrimaryAtom
import Proofs.TypeScript.Parser.PropertyName
import Proofs.TypeScript.Parser.Statement
import Proofs.TypeScript.Parser.TypeParameters
import Proofs.TypeScript.Parser.Types
import Proofs.TypeScript.Parser.Variable
import Proofs.TypeScript.Parser.Whole
import Proofs.TypeScript.Tree.Walk
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

theorem coverage.read_byte : ∀ (src : Slice U8) (pos : Usize),
    source.read_byte src pos ⦃ r =>
      r.map specByteStep = Spec.TypeScript.readByte (specSource src) pos.val ⦄ :=
  @source.read_byte_spec

theorem coverage.scan_line_terminator_sequence : ∀ (src : Slice U8) (pos : Usize),
    scanner.scan_line_terminator_sequence src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.lineTerminatorSequence (specSource src) pos.val ⦄ :=
  @scanner.scan_line_terminator_sequence_spec

theorem coverage.scan_utf8_sequence : ∀ (src : Slice U8) (pos : Usize),
    scanner.utf8.scan_utf8_sequence src pos ⦃ r =>
      r.map (fun p => (p.1.val, p.2.val)) = Spec.TypeScript.utf8Sequence (specSource src) pos.val ⦄ :=
  @scanner.utf8.scan_utf8_sequence_spec

theorem coverage.scan_source_character : ∀ (src : Slice U8) (pos : Usize),
    scanner.utf8.scan_source_character src pos ⦃ r =>
      scanner.utf8.specCharacter r = Spec.TypeScript.sourceCharacter (specSource src) pos.val ⦄ :=
  @scanner.utf8.scan_source_character_spec

theorem coverage.scan_source_start : ∀ (src : Slice U8) (pos : Usize),
    scanner.trivia.scan_source_start src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Spec.TypeScript.sourceStart (specSource src) pos.val ⦄ :=
  @scanner.trivia.scan_source_start_spec

theorem coverage.validate_utf8 : ∀ (src : Slice U8) (pos : Usize),
    scanner.utf8.validate_utf8 src pos ⦃ r =>
      scanner.utf8.specValidation r = Spec.TypeScript.validateUtf8 (specSource src) pos.val ⦄ :=
  @scanner.utf8.validate_utf8_spec

theorem coverage.scan_white_space : ∀ (src : Slice U8) (pos : Usize),
    scanner.space.scan_white_space src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.whiteSpace (specSource src) pos.val ⦄ :=
  @scanner.space.scan_white_space_spec

theorem coverage.space_run : ∀ (src : Slice U8) (pos : Usize),
    scanner.space.space_run src pos ⦃ r =>
      r.val = Spec.TypeScript.spaceRun (specSource src) pos.val ⦄ :=
  @scanner.space.space_run_spec

theorem coverage.scan_line_terminator : ∀ (src : Slice U8) (pos : Usize),
    scanner.space.scan_line_terminator src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.lineTerminator (specSource src) pos.val ⦄ :=
  @scanner.space.scan_line_terminator_spec

theorem coverage.scan_single_line_comment : ∀ (src : Slice U8) (pos : Usize),
    scanner.trivia.scan_single_line_comment src pos ⦃ r =>
      r.map specTrivia = Spec.TypeScript.singleLineComment (specSource src) pos.val ⦄ :=
  @scanner.trivia.scan_single_line_comment_spec

theorem coverage.scan_multi_line_comment : ∀ (src : Slice U8) (pos : Usize),
    scanner.trivia.scan_multi_line_comment src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Spec.TypeScript.multiLineComment (specSource src) pos.val ⦄ :=
  @scanner.trivia.scan_multi_line_comment_spec

theorem coverage.scan_conflict_marker : ∀ (src : Slice U8) (pos : Usize),
    scanner.conflict.scan_conflict_marker src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.conflictMarker (specSource src) pos.val ⦄ :=
  @scanner.conflict.scan_conflict_marker_spec

theorem coverage.scan_trivia : ∀ (src : Slice U8) (pos : Usize),
    scanner.trivia.scan_trivia src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Spec.TypeScript.Initial.triviaStep (specSource src) pos.val ⦄ :=
  @scanner.trivia.scan_trivia_spec

theorem coverage.scan_leading : ∀ (src : Slice U8) (pos : Usize),
    scanner.trivia.scan_leading src pos ⦃ r =>
      specLex scanner.trivia.specLeading r = Spec.TypeScript.Initial.leading (specSource src) pos.val ⦄ :=
  @scanner.trivia.scan_leading_spec

theorem coverage.scan_unicode_escape : ∀ (src : Slice U8) (pos : Usize),
    scanner.escape.scan_unicode_escape src pos ⦃ r =>
      r.map scanner.escape.specEscape = Spec.TypeScript.unicodeEscape (specSource src) pos.val ⦄ :=
  @scanner.escape.scan_unicode_escape_spec

theorem coverage.is_identifier_start : ∀ (code : U32),
    scanner.identifier.is_identifier_start code ⦃ r => r = Spec.TypeScript.identifierStartCode code.val ⦄ :=
  @scanner.identifier.is_identifier_start_spec

theorem coverage.is_identifier_part : ∀ (code : U32),
    scanner.identifier.is_identifier_part code ⦃ r => r = Spec.TypeScript.identifierPartCode code.val ⦄ :=
  @scanner.identifier.is_identifier_part_spec

theorem coverage.scan_identifier_start : ∀ (src : Slice U8) (pos : Usize),
    scanner.identifier.scan_identifier_start src pos ⦃ r =>
      specLex (Option.map scanner.identifier.specUnit) r =
        Spec.TypeScript.identifierStart (specSource src) pos.val ⦄ :=
  @scanner.identifier.scan_identifier_start_spec

theorem coverage.scan_identifier_part : ∀ (src : Slice U8) (pos : Usize),
    scanner.identifier.scan_identifier_part src pos ⦃ r =>
      specLex (Option.map scanner.identifier.specUnit) r =
        Spec.TypeScript.identifierPart (specSource src) pos.val ⦄ :=
  @scanner.identifier.scan_identifier_part_spec

theorem coverage.replay_unit : ∀ (src : Slice U8) (pos stop : Usize),
    scanner.name.replay_unit src pos stop ⦃ r => r.map scanner.identifier.specUnit =
      Spec.TypeScript.replayUnit (specSource src) pos.val stop.val ⦄ :=
  @scanner.name.replay_unit_spec

theorem coverage.scan_identifier_name : ∀ (src : Slice U8) (pos : Usize),
    scanner.name.scan_identifier_name src pos ⦃ r => scanner.name.NamePost (specSource src) r
      (Spec.TypeScript.identifierName (specSource src) pos.val) ⦄ :=
  @scanner.name.scan_identifier_name_spec

theorem coverage.scan_jsx_identifier : ∀ (src : Slice U8) (pos : Usize),
    scanner.name.scan_jsx_identifier src pos ⦃ r => scanner.name.NamePost (specSource src) r
      (Spec.TypeScript.jsxIdentifierName (specSource src) pos.val) ⦄ :=
  @scanner.name.scan_jsx_identifier_spec

theorem coverage.scan_private_identifier : ∀ (src : Slice U8) (pos : Usize),
    scanner.name.scan_private_identifier src pos ⦃ r => scanner.name.NamePost (specSource src) r
      (Spec.TypeScript.privateIdentifier (specSource src) pos.val) ⦄ :=
  @scanner.name.scan_private_identifier_spec

theorem coverage.scan_keyword : ∀ (src : Slice U8) (pos : Usize),
    scanner.keyword.scan_keyword src pos ⦃ r => scanner.keyword.WordPost (specSource src) r
      (Spec.TypeScript.keyword (specSource src) pos.val) ⦄ :=
  @scanner.keyword.scan_keyword_spec

theorem coverage.scan_contextual_word : ∀ (src : Slice U8) (pos : Usize),
    scanner.keyword.scan_contextual_word src pos ⦃ r => scanner.keyword.WordPost (specSource src) r
      (Spec.TypeScript.contextualWord (specSource src) pos.val) ⦄ :=
  @scanner.keyword.scan_contextual_word_spec

theorem coverage.scan_digits : ∀ (src : Slice U8) (pos : Usize) (radix : scanner.digits.Radix),
    scanner.digits.scan_digits src pos radix ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.digits (specSource src) pos.val (scanner.digits.specRadix radix) ⦄ :=
  @scanner.digits.scan_digits_spec

theorem coverage.scan_decimal_integer : ∀ (src : Slice U8) (pos : Usize),
    scanner.decimal.scan_decimal_integer src pos ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.decimalInteger (specSource src) pos.val ⦄ :=
  @scanner.decimal.scan_decimal_integer_spec

theorem coverage.scan_fraction : ∀ (src : Slice U8) (pos : Usize),
    scanner.decimal.scan_fraction src pos ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.fraction (specSource src) pos.val ⦄ :=
  @scanner.decimal.scan_fraction_spec

theorem coverage.scan_exponent : ∀ (src : Slice U8) (pos : Usize),
    scanner.decimal.scan_exponent src pos ⦃ r =>
      specLex (Option.map scanner.decimal.specExponent) r =
        Spec.TypeScript.exponent (specSource src) pos.val ⦄ :=
  @scanner.decimal.scan_exponent_spec

theorem coverage.scan_binary_integer : ∀ (src : Slice U8) (pos : Usize),
    scanner.number.scan_binary_integer src pos ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.binaryInteger (specSource src) pos.val ⦄ :=
  @scanner.number.scan_binary_integer_spec

theorem coverage.scan_octal_integer : ∀ (src : Slice U8) (pos : Usize),
    scanner.number.scan_octal_integer src pos ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.octalInteger (specSource src) pos.val ⦄ :=
  @scanner.number.scan_octal_integer_spec

theorem coverage.scan_hex_integer : ∀ (src : Slice U8) (pos : Usize),
    scanner.number.scan_hex_integer src pos ⦃ r =>
      specLex (Option.map scanner.digits.specRun) r =
        Spec.TypeScript.hexInteger (specSource src) pos.val ⦄ :=
  @scanner.number.scan_hex_integer_spec

theorem coverage.scan_legacy_integer : ∀ (src : Slice U8) (pos : Usize),
    scanner.decimal.scan_legacy_integer src pos ⦃ r => r.map scanner.decimal.specLegacy =
      Spec.TypeScript.legacyInteger (specSource src) pos.val ⦄ :=
  @scanner.decimal.scan_legacy_integer_spec

theorem coverage.scan_bigint : ∀ (src : Slice U8) (pos : Usize),
    scanner.number.scan_bigint src pos ⦃ r =>
      specLex (Option.map scanner.number.specNumber) r =
        Spec.TypeScript.bigint (specSource src) pos.val ⦄ :=
  @scanner.number.scan_bigint_spec

theorem coverage.scan_numeric_literal : ∀ (src : Slice U8) (pos : Usize),
    scanner.number.scan_numeric_literal src pos ⦃ r =>
      specLex (Option.map scanner.number.specNumber) r =
        Spec.TypeScript.numericLiteral (specSource src) pos.val ⦄ :=
  @scanner.number.scan_numeric_literal_spec

theorem coverage.scan_line_continuation : ∀ (src : Slice U8) (pos : Usize),
    scanner.string_escape.scan_line_continuation src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.lineContinuation (specSource src) pos.val ⦄ :=
  @scanner.string_escape.scan_line_continuation_spec

theorem coverage.scan_legacy_escape : ∀ (src : Slice U8) (pos : Usize),
    scanner.string_escape.scan_legacy_escape src pos ⦃ r =>
      r.map scanner.string_escape.specLegacyEscape =
        Spec.TypeScript.legacyEscape (specSource src) pos.val ⦄ :=
  @scanner.string_escape.scan_legacy_escape_spec

theorem coverage.scan_hex_escape : ∀ (src : Slice U8) (pos : Usize),
    scanner.string_escape.scan_hex_escape src pos ⦃ r =>
      specLex (Option.map scanner.string_escape.specUnit) r =
        Spec.TypeScript.hexEscape (specSource src) pos.val ⦄ :=
  @scanner.string_escape.scan_hex_escape_spec

theorem coverage.scan_escape_sequence : ∀ (src : Slice U8) (pos : Usize),
    scanner.string_escape.scan_escape_sequence src pos ⦃ r =>
      specLex (Option.map scanner.string_escape.specUnit) r =
        Spec.TypeScript.escapeSequence (specSource src) pos.val ⦄ :=
  @scanner.string_escape.scan_escape_sequence_spec

theorem coverage.scan_string_character :
    ∀ (src : Slice U8) (pos : Usize) (quote : scanner.string.StringQuote),
    scanner.string.scan_string_character src pos quote ⦃ r =>
      specLex (Option.map scanner.string_escape.specUnit) r =
        Spec.TypeScript.stringCharacter (specSource src) pos.val (scanner.string.specQuote quote) ⦄ :=
  @scanner.string.scan_string_character_spec

theorem coverage.replay_string_unit :
    ∀ (src : Slice U8) (pos stop : Usize) (quote : scanner.string.StringQuote),
    scanner.string.replay_string_unit src pos stop quote ⦃ r =>
      r.map scanner.string.specDecoded =
        (Spec.TypeScript.replayStringUnit (specSource src) pos.val stop.val
          (scanner.string.specQuote quote)).map (fun u => (u.units, u.next)) ⦄ :=
  @scanner.string.replay_string_unit_spec

theorem coverage.scan_string_literal : ∀ (src : Slice U8) (pos : Usize),
    scanner.string.scan_string_literal src pos ⦃ r =>
      scanner.string.StringPost src r (Spec.TypeScript.stringLiteral (specSource src) pos.val) ⦄ :=
  @scanner.string.scan_string_literal_spec

theorem coverage.scan_punctuator : ∀ (src : Slice U8) (pos : Usize) (mode : token.Mode),
    scanner.punctuator.scan_punctuator src pos mode ⦃ r =>
      r.map specLexeme = Spec.TypeScript.punctuator (specSource src) pos.val (specMode mode) ⦄ :=
  @scanner.punctuator.scan_punctuator_spec

theorem coverage.scan_optional_chain_punctuator : ∀ (src : Slice U8) (pos : Usize),
    scanner.punctuator.scan_optional_chain_punctuator src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.optionalChainPunctuator (specSource src) pos.val ⦄ :=
  @scanner.punctuator.scan_optional_chain_punctuator_spec

theorem coverage.scan_division_punctuator : ∀ (src : Slice U8) (pos : Usize),
    scanner.punctuator.scan_division_punctuator src pos ⦃ r =>
      r.map specLexeme = Spec.TypeScript.divisionPunctuator (specSource src) pos.val ⦄ :=
  @scanner.punctuator.scan_division_punctuator_spec

theorem coverage.scan_contextual_punctuator :
    ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode),
    scanner.punctuator.scan_contextual_punctuator src pos goal mode ⦃ r =>
      r.map specLexeme =
        Spec.TypeScript.contextualPunctuator (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ :=
  @scanner.punctuator.scan_contextual_punctuator_spec

theorem coverage.scan_type_open : ∀ (src : Slice U8) (pos : Usize) (mode : token.Mode),
    scanner.punctuator.scan_type_open src pos mode ⦃ r =>
      r.map (·.val) = Spec.TypeScript.typeOpen (specSource src) pos.val (specMode mode) ⦄ :=
  @scanner.punctuator.scan_type_open_spec

theorem coverage.scan_type_close : ∀ (src : Slice U8) (pos : Usize),
    scanner.punctuator.scan_type_close src pos ⦃ r =>
      r.map (·.val) = Spec.TypeScript.typeClose (specSource src) pos.val ⦄ :=
  @scanner.punctuator.scan_type_close_spec

theorem coverage.scan_type_prefix : ∀ (src : Slice U8) (pos : Usize),
    scanner.punctuator.scan_type_prefix src pos ⦃ r =>
      r.map specLexeme = Spec.TypeScript.typePrefix (specSource src) pos.val ⦄ :=
  @scanner.punctuator.scan_type_prefix_spec

theorem coverage.punctuator_suffix :
    ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode),
    scanner.punctuator.scan_punctuator src pos mode ⦃ whole =>
      scanner.punctuator.scan_contextual_punctuator src pos goal mode ⦃ hit =>
        scanner.punctuator.PreservesSuffix (specSource src) pos.val (specMode mode)
          (whole.map specLexeme) (hit.map specLexeme) ⦄ ⦄ :=
  @scanner.punctuator.punctuator_suffix

theorem coverage.scan_regexp_escape : ∀ (src : Slice U8) (origin pos : Usize),
    scanner.regexp.scan_regexp_escape src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r =
        Spec.TypeScript.regexpEscape (specSource src) origin.val pos.val ⦄ :=
  @scanner.regexp.scan_regexp_escape_spec

theorem coverage.scan_regexp_class : ∀ (src : Slice U8) (origin pos : Usize),
    scanner.regexp.scan_regexp_class src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r =
        Spec.TypeScript.regexpClass (specSource src) origin.val pos.val ⦄ :=
  @scanner.regexp.scan_regexp_class_spec

theorem coverage.scan_regexp_body : ∀ (src : Slice U8) (origin pos : Usize),
    scanner.regexp.scan_regexp_body src origin pos ⦃ r =>
      specLex (·.val) r = Spec.TypeScript.regexpBody (specSource src) origin.val pos.val ⦄ :=
  @scanner.regexp.scan_regexp_body_spec

theorem coverage.scan_regexp_flags : ∀ (src : Slice U8) (pos : Usize),
    scanner.regexp.scan_regexp_flags src pos ⦃ r =>
      specLex (·.val) r = Spec.TypeScript.regexpFlags (specSource src) pos.val ⦄ :=
  @scanner.regexp.scan_regexp_flags_spec

theorem coverage.scan_regexp_literal : ∀ (src : Slice U8) (pos : Usize),
    scanner.regexp.scan_regexp_literal src pos ⦃ r =>
      specLex (Option.map scanner.regexp.specLiteral) r =
        Spec.TypeScript.regexpLiteral (specSource src) pos.val ⦄ :=
  @scanner.regexp.scan_regexp_literal_spec

theorem coverage.regexp_literal_boundary : ∀ (src : Slice U8) (pos : Usize),
    scanner.regexp.scan_regexp_literal src pos ⦃ r => ∀ actual, r = .Ok (some actual) →
      scanner.regexp.Boundary (specSource src) pos.val (scanner.regexp.specLiteral actual) ⦄ :=
  @scanner.regexp.regexp_literal_boundary

theorem coverage.scan_template_escape : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_escape src pos tagged ⦃ r =>
      specLex (Option.map scanner.template.specUnit) r =
        Spec.TypeScript.templateEscape (specSource src) pos.val tagged ⦄ :=
  @scanner.template.scan_template_escape_spec

theorem coverage.template_escape_recovery : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_escape src pos tagged ⦃ r => ∀ span issue,
      r = .Ok (some (.Invalid span issue)) →
      tagged = true ∧ span.start = pos ∧ pos.val < span.stop.val ∧
      span.stop.val ≤ (specSource src).length ∧
      Spec.TypeScript.AsciiRange (specSource src) pos.val span.stop.val ∧
      (scanner.template.scan_template_escape src pos false ⦃ strict => strict = .Err issue ⦄) ⦄ :=
  @scanner.template.template_escape_recovery

theorem coverage.scan_template_step : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_step src pos tagged ⦃ r =>
      specLex scanner.template.specStep r =
        Spec.TypeScript.templateStep (specSource src) pos.val tagged ⦄ :=
  @scanner.template.scan_template_step_spec

theorem coverage.replay_template_unit : ∀ (src : Slice U8) (pos stop : Usize),
    scanner.template.replay_template_unit src pos stop ⦃ r =>
      r.map (scanner.template.specValue (specSource src)) =
        (Spec.TypeScript.replayTemplateUnit (specSource src) pos.val stop.val).map
          (scanner.template.viewUnit (specSource src)) ⦄ :=
  @scanner.template.replay_template_unit_spec

theorem coverage.scan_template_literal :
    ∀ (src : Slice U8) (pos : Usize) (continuation tagged : Bool),
    scanner.template.scan_template_literal src pos continuation tagged ⦃ r =>
      scanner.template.TemplatePost src r
        (Spec.TypeScript.templateLiteral (specSource src) pos.val continuation tagged) ⦄ :=
  @scanner.template.scan_template_literal_spec

theorem coverage.scan_no_substitution_template : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_no_substitution_template src pos tagged ⦃ r =>
      scanner.template.TemplatePost src r
        (Spec.TypeScript.noSubstitutionTemplate (specSource src) pos.val tagged) ⦄ :=
  @scanner.template.scan_no_substitution_template_spec

theorem coverage.scan_template_head : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_head src pos tagged ⦃ r =>
      scanner.template.TemplatePost src r
        (Spec.TypeScript.templateHead (specSource src) pos.val tagged) ⦄ :=
  @scanner.template.scan_template_head_spec

theorem coverage.scan_template_middle : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_middle src pos tagged ⦃ r =>
      scanner.template.TemplatePost src r
        (Spec.TypeScript.templateMiddle (specSource src) pos.val tagged) ⦄ :=
  @scanner.template.scan_template_middle_spec

theorem coverage.scan_template_tail : ∀ (src : Slice U8) (pos : Usize) (tagged : Bool),
    scanner.template.scan_template_tail src pos tagged ⦃ r =>
      scanner.template.TemplatePost src r
        (Spec.TypeScript.templateTail (specSource src) pos.val tagged) ⦄ :=
  @scanner.template.scan_template_tail_spec

theorem coverage.scan_jsx_attribute_string : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_attribute_string src pos ⦃ r =>
      specLex (Option.map specSpan) r = Spec.TypeScript.jsxAttributeString (specSource src) pos.val ⦄ :=
  @scanner.jsx.scan_jsx_attribute_string_spec

theorem coverage.jsx_attribute_bytes : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_attribute_string src pos ⦃ r => ∀ span, r = .Ok (some span) →
      ∃ q : Spec.TypeScript.StringQuote, ∃ body : Spec.TypeScript.Source, q.byte ∉ body ∧
        (specSpan span).bytes (specSource src) = q.byte :: (body ++ [q.byte]) ⦄ :=
  @scanner.jsx.jsx_attribute_bytes

theorem coverage.jsx_attribute_error : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_attribute_string src pos ⦃ r => ∀ e, r = .Err e →
      specLexError e = ⟨.unterminatedString, (specSource src).length⟩ ∧
      ∃ q start, Spec.TypeScript.stringStart (specSource src) pos.val = some (q, start) ∧
        q.byte ∉ (specSource src).drop start ⦄ :=
  @scanner.jsx.jsx_attribute_error

theorem coverage.scan_jsx_delimiter : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_delimiter src pos ⦃ r =>
      r.map specLexeme = Spec.TypeScript.jsxDelimiter (specSource src) pos.val ⦄ :=
  @scanner.jsx.scan_jsx_delimiter_spec

theorem coverage.scan_jsx_text : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_text src pos ⦃ r => specLex (Option.map scanner.jsx.specText) r =
      Spec.TypeScript.jsxText (specSource src) pos.val ⦄ :=
  @scanner.jsx.scan_jsx_text_spec

theorem coverage.jsx_text_boundary : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_text src pos ⦃ r => ∀ t, r = .Ok (some t) →
      t.span.start = pos ∧ pos.val < t.span.stop.val ∧ t.span.stop.val ≤ (specSource src).length ∧
        Spec.TypeScript.jsxTextStep (specSource src) t.span.stop.val = .ok none ⦄ :=
  @scanner.jsx.jsx_text_boundary

open Spec.TypeScript in
theorem coverage.jsx_text_whitespace : ∀ (src : Slice U8) (pos : Usize) (_ : 0 < pos.val),
    scanner.jsx.scan_jsx_text src pos ⦃ r => ∀ t, r = .Ok (some t) →
      ∃ final vs, JsxSteps (specSource src) pos.val .horizontal t.span.stop.val final vs ∧
        (t.all_white_spaces = true ↔
          (∀ v ∈ vs, v ∈ whiteSpaceCodes ∨ v ∈ lineTerminatorCodes.map Prod.snd) ∧
          ∃ v ∈ vs, v ∈ lineTerminatorCodes.map Prod.snd) ⦄ :=
  @scanner.jsx.jsx_text_whitespace

open Spec.TypeScript in
theorem coverage.jsx_text_error : ∀ (src : Slice U8) (pos : Usize),
    scanner.jsx.scan_jsx_text src pos ⦃ r => ∀ e, r = .Err e →
      jsxDelimiter (specSource src) pos.val = none ∧
      ∃ last s vs, JsxSteps (specSource src) pos.val .horizontal last s vs ∧
        jsxTextStep (specSource src) last = .error (specLexError e) ⦄ :=
  @scanner.jsx.jsx_text_error

theorem coverage.scan_correct : ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode),
    scanner.scan src pos goal mode ⦃ r =>
      specScan r = Spec.TypeScript.Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ :=
  @scanner.scan_correct

open Spec.TypeScript in
theorem coverage.scan_valid : ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode),
    scanner.scan src pos goal mode ⦃ r => ∀ t, r = .Ok t →
      Token.ValidAt src.length pos.val (specToken t) ∧ t.goal = goal ∧
        (t.kind ≠ .Eof → pos.val < t.span.stop.val) ⦄ :=
  @scanner.scan_valid

theorem coverage.scan_at_end :
    ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) (_ : pos.val = src.length),
    scanner.scan src pos goal mode ⦃ r => ∃ t, r = .Ok t ∧ t.kind = .Eof ∧ t.span = ⟨pos, pos⟩ ∧
      t.goal = goal ∧ t.leading.val = [] ∧ t.flags = ⟨false, false⟩ ⦄ :=
  @scanner.scan_at_end

theorem coverage.scan_jsx_resume : ∀ (src : Slice U8) (pos : Usize) (mode : token.Mode),
    scanner.scan src pos .JsxChild mode ⦃ r => ∀ t, r = .Ok t →
      t.span.start = pos ∧ t.leading.val = [] ⦄ :=
  @scanner.scan_jsx_resume

open Spec.TypeScript in
theorem coverage.scan_line_break_iff :
    ∀ (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode),
    scanner.scan src pos goal mode ⦃ r => ∀ t, r = .Ok t →
      t.preceding_line_break ⦃ flag => flag = true ↔ ∃ i n, pos.val ≤ i ∧ n ≤ t.span.start.val ∧
        lineTerminatorSequence (specSource src) i = some n ⦄ ⦄ :=
  @scanner.scan_line_break_iff

theorem coverage.arena_empty : tree.Arena.empty ⦃ a => a.nodes.val = [] ⦄ :=
  tree.Arena.arena_empty_spec

theorem coverage.arena_push : ∀ (a : tree.Arena) (n : tree.Node) (_ : U32.max < Usize.max),
    tree.Arena.push a n ⦃ r a' =>
      (r = .Err .TooLarge ∧ a' = a ∧ U32.max < a.nodes.val.length) ∨
      ∃ id, r = .Ok id ∧ id.val = a.nodes.val.length ∧ id.val ≤ U32.max ∧
        a'.nodes.val = a.nodes.val ++ [n] ⦄ :=
  @tree.Arena.arena_push_spec

theorem coverage.arena_node : ∀ (a : tree.Arena) (id : tree.NodeId),
    tree.Arena.node a id ⦃ r => r = a.nodes.val[id.val]? ⦄ :=
  @tree.Arena.arena_node_spec

open Spec.TypeScript tree.children in
theorem coverage.children_of : ∀ {src : Source} {a : tree.Arena} {p : tree.NodeId} {v : Initial.Node}
    (_ : parser.Means src a p v),
    Children.of p ⦃ c => c.parent = p ∧ Children.Cursor src a c v.kind.children ⦄ :=
  @Children.children_of_spec

open Spec.TypeScript tree.children in
theorem coverage.children_next : ∀ {src : Source} {a : tree.Arena} {c : Children} {xs : List Initial.Node}
    (_ : Children.Cursor src a c xs),
    Children.next c a ⦃ r out => Children.Advance src a c.parent xs r out ⦄ :=
  @Children.children_next_spec

open Spec.TypeScript tree.walk in
theorem coverage.walk_from_root : ∀ {src : Source} {a : tree.Arena} {p : tree.NodeId}
    {v : Initial.Node} (_ : parser.Means src a p v),
    Walk.from_root p ⦃ out => Walk.Ready src a out v.events ⦄ :=
  @Walk.walk_from_root_spec

open Spec.TypeScript tree.walk in
theorem coverage.walk_next : ∀ {src : Source} {a : tree.Arena} {w : Walk} {es : List Initial.Event}
    (_ : Walk.Ready src a w es),
    Walk.next w a ⦃ r out => Walk.Step src a es r out ⦄ :=
  @Walk.walk_next_spec

open trace.Trace in
theorem coverage.trace_empty : trace.Trace.empty ⦃ t => Valid t ∧ t.live.val = 0 ∧ tokens t = [] ⦄ :=
  trace_empty_spec

theorem coverage.trace_checkpoint : ∀ (t : trace.Trace), trace.Trace.checkpoint t ⦃ n => n = t.live ⦄ :=
  @trace.Trace.trace_checkpoint_spec

open trace.Trace in
theorem coverage.trace_token : ∀ (t : trace.Trace) (i : Usize) (_ : Valid t),
    trace.Trace.token t i ⦃ r => r = (tokens t)[i.val]? ⦄ :=
  @trace_token_spec

open trace.Trace in
theorem coverage.trace_rewind : ∀ (t : trace.Trace) (p : Usize) (_ : Valid t),
    rewind t p ⦃ u => Valid u ∧ u.slots = t.slots ∧ u.live.val = min p.val t.live.val ∧
      tokens u = (tokens t).take p.val ⦄ :=
  @trace_rewind_spec

open trace.Trace in
theorem coverage.trace_push : ∀ (t : trace.Trace) (x : token.Token) (_ : Valid t),
    push t x ⦃ r t' =>
      (r = .Err .TooLarge ∧ t' = t ∧ t.live.val = Usize.max) ∨
      (r = .Ok () ∧ Valid t' ∧ t'.live.val = t.live.val + 1 ∧ tokens t' = tokens t ++ [x]) ⦄ :=
  @trace_push_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.terminal : ∀ (src : Slice U8) (log : trace.Trace) (pos : Usize) (mode : token.Mode)
    (want : parser.Terminal) (_ : log.Valid) (owner : Rule) (call : Call Value),
    parser.terminal src log pos mode want ⦃ r out =>
      parser.TerminalPost log r out (eval (specSource src) call (.root (specMode mode)) pos.val
        (.tok (owner := owner) (specGoal want.goal) (specTokenKind want.kind))) ⦄ :=
  @parser.terminal_spec

open Spec.TypeScript in
theorem coverage.parse_rule : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (d : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode) (_ : q.context = parser.full.project ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.dispatch.parse_rule src s q d ⦃ r out =>
      parser.dispatch.StagePost (parser.dispatch.ValueRel (specSource src)) s r out
        (Initial.run Full.stage (specSource src) q.depth.val (parser.rule.decode d) ctx q.pos.val) ⦄ :=
  @parser.dispatch.parse_rule_spec

open Spec.TypeScript in
theorem coverage.probe_incremental : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (d : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode)
    (_ : parser.driver.EntryContext (specSource src) s (parser.rule.decode d) q.context ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.driver.probe_incremental src s q d ⦃ r out =>
      parser.dispatch.StagePost (parser.dispatch.ValueRel (specSource src)) s r out
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          (parser.rule.decode d) ctx q.pos.val) ⦄ :=
  @parser.driver.probe_incremental_spec

open Spec.TypeScript in
theorem coverage.probe_complete : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (k : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode) (_ : parser.driver.EntryContext (specSource src) s (parser.rule.decode k) q.context ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.driver.probe_incremental src s q k ⦃ r out =>
      parser.dispatch.CompletePost
        (parser.driver.EntryRel (specSource src) q.pos.val (parser.rule.decode k)) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val (parser.rule.decode k) ctx q.pos.val) ⦄ :=
  @parser.driver.probe_complete_spec

theorem coverage.first_pass : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (depth : Usize) (_ : U32.max < Usize.max),
    parser.full.file.first_pass src kind depth ⦃ r =>
      parser.full.file.FirstResult (specSource src) kind depth.val r ⦄ :=
  @parser.full.file.first_pass_spec

theorem coverage.of_name : ∀ (src : Slice U8) (path : String)
    (_ : specSource src = Spec.Lexical.utf8_text path),
    parser.full.file_name.of_name src ⦃ kind =>
      kind.map parser.full.file.FileKind.spec = Spec.TypeScript.FileKind.ofName path ⦄ :=
  @parser.full.file_name.of_name_spec

theorem coverage.javascript_of_name : ∀ (src : Slice U8),
    parser.full.javascript.of_name src ⦃ kind =>
      kind.map parser.full.javascript.FileKind.spec = Spec.TypeScript.JavaScript.FileKind.ofBytes (specSource src) ⦄ :=
  @parser.full.javascript.javascript_of_name_spec

theorem coverage.javascript_source_type : ∀ (kind : parser.full.javascript.FileKind)
    (base : parser.full.javascript.SourceType),
    kind.source_type base ⦃ r => r.spec = kind.spec.sourceType base.spec ⦄ :=
  @parser.full.javascript.javascript_source_type_spec

theorem coverage.javascript_scanner_mode : ∀ (kind : parser.full.javascript.FileKind),
    kind.scanner_mode ⦃ r => specMode r = kind.spec.scannerMode ⦄ :=
  @parser.full.javascript.javascript_scanner_mode_spec

theorem coverage.javascript_disjoint : ∀ (src : Slice U8) (path : String)
    (_ : specSource src = Spec.Lexical.utf8_text path),
    parser.full.javascript.of_name src ⦃ js =>
      parser.full.file_name.of_name src ⦃ ts => js ≠ none → ts = none ⦄ ⦄ :=
  @parser.full.javascript.javascript_disjoint_spec

open Spec.TypeScript in
theorem coverage.javascript_probe : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (k : parser.rule.Rule) (goal : parser.full.javascript.SourceType)
    (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : parser.driver.EntryContext (specSource src) s (parser.rule.decode k) q.context ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.full.javascript.probe_incremental src s q k goal ⦃ r out =>
      parser.dispatch.CompletePost
        (parser.driver.EntryRel (specSource src) q.pos.val (parser.rule.decode k)) s r out
        (Initial.run (JavaScript.grammar (.javascript goal.spec)) (specSource src)
          q.depth.val (parser.rule.decode k) ctx q.pos.val) ⦄ :=
  @parser.full.javascript.javascript_probe_spec

open Spec.TypeScript in
theorem coverage.javascript_comparisons : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (goal : parser.full.javascript.SourceType)
    (_ : specSource src = Initial.ascii "f<T>(x)") (_ : q.pos.val = 0)
    (_ : q.depth.val = 96) (_ : q.context = parser.full.project (.root (specMode s.mode)))
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.full.javascript.probe_incremental src s q (.Node .Expression) goal ⦃ r out =>
      parser.full.javascript.ExpressionView (specSource src) s r out JavaScript.Angle.comparisons ⦄ :=
  @parser.full.javascript.javascript_comparisons_spec

open Spec.TypeScript in
theorem coverage.typescript_call : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (_ : specSource src = Initial.ascii "f<T>(x)") (_ : q.pos.val = 0)
    (_ : q.depth.val = 96) (_ : q.context = parser.full.project (.root (specMode s.mode)))
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.driver.probe_incremental src s q (.Node .Expression) ⦃ r out =>
      parser.full.javascript.ExpressionView (specSource src) s r out JavaScript.Angle.call ⦄ :=
  @parser.full.javascript.typescript_call_spec

open Spec.TypeScript in
theorem coverage.javascript_typed_miss : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (k : parser.rule.Rule) (goal : parser.full.javascript.SourceType)
    (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : parser.driver.EntryContext (specSource src) s (parser.rule.decode k) q.context ctx)
    (_ : JavaScript.typedOnly (parser.rule.decode k) = true) (d : Nat) (_ : q.depth.val = d + 1)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.full.javascript.probe_incremental src s q k goal ⦃ r out =>
      parser.dispatch.CompletePost
        (parser.driver.EntryRel (specSource src) q.pos.val (parser.rule.decode k)) s r out
        (.fail .miss) ⦄ :=
  @parser.full.javascript.javascript_typed_miss_spec

open Spec.TypeScript in
theorem coverage.javascript_binding_error : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (goal : parser.full.javascript.SourceType)
    (_ : specSource src = JavaScript.Annotation.binding) (_ : q.pos.val = 0)
    (_ : q.depth.val = 128) (_ : q.context = parser.full.project (.root (specMode s.mode)))
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.full.javascript.probe_incremental src s q (.Items .File) goal ⦃ r out =>
      (∃ p : Usize, r = .Err (.Parse (.SyntaxError p)) ∧ p.val = 11) ∨
      (r = .Err (.Parse .TooLarge) ∧
        (U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length)) ⦄ :=
  @parser.full.javascript.javascript_binding_error_spec

open parser.full.javascript in
theorem coverage.javascript_parse_source_file : ∀ (src : Slice U8) (kind : FileKind)
    (base : SourceType) (depth : Usize) (_ : U32.max < Usize.max),
    source.parse_source_file src kind base depth ⦃ r => source.SourcePost src kind base depth r ⦄ :=
  @source.javascript_parse_source_file_spec

open parser.full.javascript in
theorem coverage.javascript_file_view : ∀ (src : Slice U8) (kind : FileKind) (base : SourceType)
    (depth : Usize) (_ : U32.max < Usize.max) (x : source.SourceFile)
    (_ : source.parse_source_file src kind base depth = ok (.Ok x)),
    ∃ f tr, Spec.TypeScript.JavaScript.parseFile (specSource src) kind.spec base.spec =
      .hit f (specSource src).length tr ∧ source.FileView (specSource src) kind base x f tr :=
  @source.javascript_file_view_spec

open parser.full.javascript in
theorem coverage.javascript_sufficient_depth : ∀ (src : Slice U8) (kind : FileKind)
    (base : SourceType) (_ : U32.max < Usize.max) (depth : Usize)
    (_ : parser.driver.memory.sufficient_depth (Slice.len src) = ok (some depth)),
    source.parse_source_file src kind base depth ⦃ r => r ≠ .Err (.Parse .Exhausted) ⦄ :=
  @source.javascript_sufficient_depth_spec

open parser.full.javascript parser.full.check_stack Spec.TypeScript in
theorem coverage.javascript_module_run : ∀ (src : Slice U8) (x : source.SourceFile) (limit : Usize)
    (root : Full.Node) (_ : x.tree (specSource src) = some root),
    module_syntax.run x limit ⦃ r => PostFor JavaScript.checkAlternatives limit.val
      (root.visits []) (JavaScript.ModuleSyntax.check root) r ⦄ :=
  @module_syntax.javascript_module_run_spec

open parser.full.javascript in
theorem coverage.javascript_read : ∀ (src : Slice U8) (kind : FileKind) (base : SourceType)
    (depth limit : Usize) (_ : U32.max < Usize.max),
    checked.read src kind base depth limit ⦃ r => checked.ReadPost src kind base depth limit r ⦄ :=
  @checked.javascript_read_spec

open parser.full.javascript in
theorem coverage.javascript_import_type : ∀ (src : Slice U8)
    (_ : specSource src = Spec.TypeScript.JavaScript.ModuleExamples.importSource)
    (_ : U32.max < Usize.max),
    checked.read src .Js .Module 128#usize 3#usize ⦃ r =>
      (∃ i, r = .Err (.Violation i) ∧ specSpan i.span = ⟨0, 22⟩ ∧ i.priority.val = 352) ∨
      (r = .Err (.File (.Parse .TooLarge)) ∧
        source.SourcePost src .Js .Module 128#usize (.Err (.Parse .TooLarge))) ⦄ :=
  @checked.javascript_import_type_spec

theorem coverage.issues : ∀ src : Slice U8,
    parser.full.pragma.issues src ⦃ xs =>
      xs.val.map parser.full.pragma.PragmaIssue.view =
        Spec.TypeScript.Full.pragmaIssues (Spec.TypeScript.Full.filePragmas (specSource src)) ⦄ :=
  @parser.full.pragma.issues_spec

theorem coverage.first : ∀ src : Slice U8,
    parser.full.pragma.first src ⦃ item =>
      item.map parser.full.pragma.PragmaIssue.view =
        (Spec.TypeScript.Full.pragmaIssues (Spec.TypeScript.Full.filePragmas (specSource src))).head? ⦄ :=
  @parser.full.pragma.first_spec

open Spec.TypeScript in
theorem coverage.select : ∀ (src : Slice U8) (s : parser.full.Parser)
    (entries : Slice parser.full.file.FirstElement) {kind : Spec.TypeScript.FileKind}
    {first : List (Full.FirstElement (specSource src) kind)}
    (_ : parser.full.file.Entries (specSource src) s entries.val first),
    parser.full.file_module.select src s entries ⦃ x =>
      parser.full.file_module.Selection.Valid s x first ⦄ :=
  @parser.full.file_module.select_spec

open Spec.TypeScript in
theorem coverage.indicator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (statements : parser.full.Items) {ns : List Full.Node}
    (_ : parser.full.Resolved (specSource src) s statements.values.val ns),
    parser.full.file_module.indicator src s statements ⦃ answer =>
      parser.full.resolveOptional (parser.full.decode (specSource src) s.nodes.val) answer =
        some (Full.fileModuleIndicator (specSource src) ns) ⦄ :=
  @parser.full.file_module.indicator_spec

theorem coverage.read_selected : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (depth : Usize) (_ : U32.max < Usize.max),
    parser.full.file_reparse.read_selected src kind depth ⦃ r =>
      parser.full.file_reparse.ReadPost (specSource src) kind depth.val r ⦄ :=
  @parser.full.file_reparse.read_selected_spec

open Spec.TypeScript in
theorem coverage.parse_external_module_indicator : ∀ (src : Slice U8)
    (selected : parser.full.file_reparse.Selected) {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec}
    (_ : selected.Valid (specSource src) kind f)
    (_ : Full.parseFile (specSource src) kind.spec = .ok f),
    parser.full.file_module.parse_external_module_indicator src selected ⦃ result =>
      Full.indicatorBody.run kind.spec (specSource src) = some result.1.choice ∧
      parser.full.resolveOptional (parser.full.decode (specSource src) selected.state.nodes.val)
        result.2 = some f.indicator ⦄ :=
  @parser.full.file_module.parse_external_module_indicator_spec

open Spec.TypeScript in
theorem coverage.parse_reparse_module : ∀ (src : Slice U8)
    (selected : parser.full.file_reparse.Selected) {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec}
    (_ : selected.Valid (specSource src) kind f)
    (_ : Full.parseFile (specSource src) kind.spec = .ok f),
    parser.full.file_operation.parse_reparse_module selected ⦃ result =>
      Full.reparseBody.run kind.spec (specSource src) =
        result.map parser.full.file_operation.Reparse.choice ⦄ :=
  @parser.full.file_operation.parse_reparse_module_spec

theorem coverage.read_choices : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (depth : Usize) (_ : U32.max < Usize.max),
    parser.full.file_operation.read_choices src kind depth ⦃ r =>
      parser.full.file_operation.ChoicePost (specSource src) kind depth.val r ⦄ :=
  @parser.full.file_operation.read_choices_spec

open Spec.TypeScript in
theorem coverage.parse_pragma : ∀ (src : Slice U8) (kind : FileKind),
    parser.full.pragma.entry.parse_pragma src ⦃ r =>
      r.map parser.full.pragma.entry.Pragma.view = Full.singlePragma (specSource src) ∧
      Full.pragmaBody.run kind (specSource src) =
        (r.map parser.full.pragma.entry.Pragma.view).map Full.Pragma.choice ⦄ :=
  @parser.full.pragma.entry.parse_pragma_spec

open Spec.TypeScript in
theorem coverage.parse_reference_directive : ∀ (src : Slice U8) (kind : FileKind)
    (item : Option parser.full.pragma.entry.Pragma)
    (_ : item.map parser.full.pragma.entry.Pragma.view = Full.singlePragma (specSource src)),
    parser.full.pragma.entry.parse_reference_directive item ⦃ r =>
      r.map parser.full.pragma.entry.Reference.view =
        (Full.singlePragma (specSource src)).bind Full.Pragma.referenceValue ∧
      Full.referenceBody.run kind (specSource src) =
        (r.map parser.full.pragma.entry.Reference.view).map Full.ReferenceDirective.choice ⦄ :=
  @parser.full.pragma.entry.parse_reference_directive_spec

open Spec.TypeScript in
theorem coverage.parse_amd_directive : ∀ (src : Slice U8) (kind : FileKind)
    (item : Option parser.full.pragma.entry.Pragma)
    (_ : item.map parser.full.pragma.entry.Pragma.view = Full.singlePragma (specSource src)),
    parser.full.pragma.entry.parse_amd_directive item ⦃ r =>
      r.map parser.full.pragma.entry.Amd.view =
        (Full.singlePragma (specSource src)).bind Full.Pragma.amdValue ∧
      Full.amdBody.run kind (specSource src) =
        (r.map parser.full.pragma.entry.Amd.view).map Full.AmdDirective.choice ⦄ :=
  @parser.full.pragma.entry.parse_amd_directive_spec

open Spec.TypeScript in
theorem coverage.source_hints : ∀ (src : Slice U8) (pass : parser.full.file.FirstPass)
    (d : Usize) {first : Full.FirstRows (specSource src) pass.kind.spec}
    (_ : pass.Valid (specSource src) first) (_ : U32.max < Usize.max),
    parser.full.file_hints.source_hints src pass d ⦃ r =>
      parser.full.file_hints.HintPost (specSource src) d.val (Full.sourceHints first) r ⦄ :=
  @parser.full.file_hints.source_hints_spec

theorem coverage.parse_source_file : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (depth : Usize) (_ : U32.max < Usize.max),
    parser.full.source_file.parse_source_file src kind depth ⦃ r =>
      parser.full.source_file.SourcePost (specSource src) kind depth.val r ⦄ :=
  @parser.full.source_file.parse_source_file_spec

theorem coverage.sufficient_depth_source : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (_ : U32.max < Usize.max) {n : Usize}
    (_ : parser.driver.memory.sufficient_depth (Slice.len src) = ok (some n)),
    parser.full.source_file.parse_source_file src kind n ⦃ r =>
      r ≠ .Err (.Parse (.Parse .Exhausted)) ⦄ :=
  @parser.driver.memory.sufficient_depth_source

open Spec.TypeScript parser.full in
theorem coverage.read : ∀ (src : Slice U8) (s : text.Span) (how : check_keys.Spelling),
    check_keys.read src s how ⦃ r => check_keys.Valid src r
      (Full.SourceKey.value (specSource src) (specSpan s) how.view) ⦄ :=
  @parser.full.check_keys.read_spec

open parser.full in
theorem coverage.take : ∀ {src : Slice U8} {k : check_keys.Key} {xs : List Nat}
    (_ : k.Reads src xs), check_keys.take src k ⦃ r => check_keys.Took src xs r ⦄ :=
  @parser.full.check_keys.take_spec

open parser.full in
theorem coverage.equal : ∀ {src : Slice U8} {left right : check_keys.Key} {xs ys : List Nat}
    (_ : left.Reads src xs) (_ : right.Reads src ys),
    check_keys.equal src left right ⦃ answer => answer = (xs == ys) ⦄ :=
  @parser.full.check_keys.equal_spec

open parser.full in
theorem coverage.word : ∀ {src : Slice U8} {key : check_keys.Key} {xs : List Nat}
    (_ : key.Reads src xs) (expected : Slice U8),
    check_keys.word src key expected ⦃ answer => answer = (xs == specSource expected) ⦄ :=
  @parser.full.check_keys.word_spec

open Spec.TypeScript parser.full in
theorem coverage.spells : ∀ (src : Slice U8) (s : text.Span) (how : check_keys.Spelling)
    (text : Slice U8), check_keys.spells src s how text ⦃ b =>
      b = (Full.SourceKey.value (specSource src) (specSpan s) how.view == some (specSource text)) ⦄ :=
  @parser.full.check_keys.spells_spec

open parser.full in
theorem coverage.present_equal : ∀ {src : Slice U8} {left right : Option check_keys.Key}
    {xs ys : Option (List Nat)} (_ : check_keys.Valid src left xs) (_ : check_keys.Valid src right ys),
    check_keys.present_equal src left right ⦃ answer => answer = xs.any (fun key => ys == some key) ⦄ :=
  @parser.full.check_keys.present_equal_spec

open Spec.TypeScript parser.full in
theorem coverage.direct : ∀ (src : Slice U8) {info : check_view.Header} {n : Full.Node}
    (_ : check_view.HeaderRel info n),
    check_key_view.direct src info ⦃ r => check_key_view.Direct.Valid src n r ⦄ :=
  @parser.full.check_key_view.direct_spec

open Spec.TypeScript in
theorem coverage.parse_negative : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (d : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode) (_ : q.context = parser.full.project ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.dispatch.parse_negative src s q d ⦃ r out =>
      parser.dispatch.StagePost (parser.dispatch.UnitRel q.pos.val) s r out
        (Initial.negativeReply q.pos.val
          (Initial.run Full.stage (specSource src) q.depth.val (parser.rule.decode d) ctx q.pos.val)) ∧
      out.log.entries = s.log.entries ∧ out.log.live = s.log.live ⦄ :=
  @parser.dispatch.parse_negative_spec

open Spec.TypeScript in
theorem coverage.parse_optional : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (d : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode) (_ : q.context = parser.full.project ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.dispatch.parse_optional src s q d ⦃ r out =>
      parser.dispatch.OptionalPost (specSource src) s r out
        (Initial.run Full.stage (specSource src) q.depth.val (parser.rule.decode d) ctx q.pos.val) ⦄ :=
  @parser.dispatch.parse_optional_spec

open Spec.TypeScript in
theorem coverage.parse_choice : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (first second : parser.rule.Rule) (ctx : Initial.Context)
    (_ : ctx.mode = specMode s.mode) (_ : q.context = parser.full.project ctx)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.dispatch.parse_choice src s q first second ⦃ r out =>
      parser.dispatch.ChoicePost (specSource src) s r out
        (Initial.run Full.stage (specSource src) q.depth.val (parser.rule.decode first) ctx q.pos.val)
        (Initial.run Full.stage (specSource src) q.depth.val (parser.rule.decode second) ctx q.pos.val) ⦄ :=
  @parser.dispatch.parse_choice_spec

theorem coverage.parser_empty : ∀ (mode : token.Mode),
    parser.Parser.empty mode ⦃ s => s.mode = mode ∧ s.log.Valid ∧ s.log.live.val = 0 ∧
      s.log.tokens = [] ∧ s.arena.nodes.val = [] ⦄ :=
  @parser.Parser.parser_empty_spec

theorem coverage.parser_node : ∀ (s : parser.Parser) (span : text.Span) (kind : tree.NodeKind)
    (_ : U32.max < Usize.max),
    parser.Parser.node s span kind ⦃ r s' =>
      (r = .Err .TooLarge ∧ s' = s ∧ U32.max < s.arena.nodes.val.length) ∨
      ∃ id, r = .Ok ⟨id, span⟩ ∧ id.val = s.arena.nodes.val.length ∧ id.val ≤ U32.max ∧
        s'.mode = s.mode ∧ s'.log = s.log ∧ s'.arena.nodes.val = s.arena.nodes.val ++ [⟨span, kind⟩] ⦄ :=
  @parser.Parser.parser_node_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parser_ident : ∀ (s : parser.Parser) (src : Slice U8) (pos : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max) (owner : Rule) (call : Call Value),
    parser.Parser.ident s src pos ⦃ r out =>
      parser.Parser.IdentPost (specSource src) s r out
        (eval (specSource src) call (.root (specMode s.mode)) pos.val (Initial.ident (r := owner))) ⦄ :=
  @parser.Parser.parser_ident_spec

open Spec.TypeScript in
theorem coverage.parse_binding_identifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_binding_identifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .binding_identifier ctx q.pos.val) ⦄ :=
  @parser.primary.parse_binding_identifier_spec

open Spec.TypeScript in
theorem coverage.parse_property_identifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_property_identifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .property_identifier ctx q.pos.val) ⦄ :=
  @parser.primary.parse_property_identifier_spec

open Spec.TypeScript in
theorem coverage.parse_identifier_reference : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_identifier_reference src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .identifier_reference ctx q.pos.val) ⦄ :=
  @parser.primary.parse_identifier_reference_spec

open Spec.TypeScript in
theorem coverage.parse_label_identifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_label_identifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .label_identifier ctx q.pos.val) ⦄ :=
  @parser.primary.parse_label_identifier_spec

open Spec.TypeScript in
theorem coverage.parse_modifier_list : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.modifier_list.parse_modifier_list src s q ⦃ r out =>
      parser.full.ItemsPost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .modifier_list ctx q.pos.val) ⦄ :=
  @parser.modifier_list.parse_modifier_list_spec

open Spec.TypeScript in
theorem coverage.parse_named_imports : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named_list.parse_named_imports src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .named_imports ctx q.pos.val) ⦄ :=
  @parser.named_list.parse_named_imports_spec

open Spec.TypeScript in
theorem coverage.parse_named_exports : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named_list.parse_named_exports src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .named_exports ctx q.pos.val) ⦄ :=
  @parser.named_list.parse_named_exports_spec

open Spec.TypeScript in
theorem coverage.parse_named_bindings : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.clause.parse_named_bindings src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .named_bindings ctx q.pos.val) ⦄ :=
  @parser.clause.parse_named_bindings_spec

open Spec.TypeScript in
theorem coverage.parse_export_clause : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.clause.parse_export_clause src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .export_clause ctx q.pos.val) ⦄ :=
  @parser.clause.parse_export_clause_spec

open Spec.TypeScript in
theorem coverage.parse_import_clause : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.clause.parse_import_clause src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .import_clause ctx q.pos.val) ⦄ :=
  @parser.clause.parse_import_clause_spec

open Spec.TypeScript in
theorem coverage.parse_entity_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.entity.parse_entity_name src s q ⦃ r out =>
      parser.full.AtPost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .entity_name ctx q.pos.val) ⦄ :=
  @parser.entity.parse_entity_name_spec

open Spec.TypeScript in
theorem coverage.parse_import_specifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.specifier.parse_import_specifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .import_specifier ctx q.pos.val) ⦄ :=
  @parser.specifier.parse_import_specifier_spec

open Spec.TypeScript in
theorem coverage.parse_export_specifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.specifier.parse_export_specifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .export_specifier ctx q.pos.val) ⦄ :=
  @parser.specifier.parse_export_specifier_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_member_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_member.parse_jsx_member_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_member_name ctx q.pos.val) ⦄ :=
  @parser.jsx_member.parse_jsx_member_name_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_tag_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_member.parse_jsx_tag_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_tag_name ctx q.pos.val) ⦄ :=
  @parser.jsx_member.parse_jsx_tag_name_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_closing_element : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_member.parse_jsx_closing_element src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_closing_element ctx q.pos.val) ⦄ :=
  @parser.jsx_member.parse_jsx_closing_element_spec

open Spec.TypeScript in
theorem coverage.parse_break_statement : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jump.parse_break_statement src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .break_statement ctx q.pos.val) ⦄ :=
  @parser.jump.parse_break_statement_spec

open Spec.TypeScript in
theorem coverage.parse_continue_statement : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jump.parse_continue_statement src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .continue_statement ctx q.pos.val) ⦄ :=
  @parser.jump.parse_continue_statement_spec

open Spec.TypeScript in
theorem coverage.parse_debugger_statement : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jump.parse_debugger_statement src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .debugger_statement ctx q.pos.val) ⦄ :=
  @parser.jump.parse_debugger_statement_spec

open Spec.TypeScript in
theorem coverage.parse_namespace_export_declaration : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.export_namespace.parse_namespace_export_declaration src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .namespace_export_declaration ctx q.pos.val) ⦄ :=
  @parser.export_namespace.parse_namespace_export_declaration_spec

open Spec.TypeScript in
theorem coverage.parse_modifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.modifier.parse_modifier src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .modifier ctx q.pos.val) ⦄ :=
  @parser.modifier.parse_modifier_spec

open Spec.TypeScript in
theorem coverage.parse_qualified_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.qualified.parse_qualified_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .qualified_name ctx q.pos.val) ⦄ :=
  @parser.qualified.parse_qualified_name_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_opening_fragment : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_delimiter.parse_jsx_opening_fragment src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_opening_fragment ctx q.pos.val) ⦄ :=
  @parser.jsx_delimiter.parse_jsx_opening_fragment_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_closing_fragment : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_delimiter.parse_jsx_closing_fragment src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_closing_fragment ctx q.pos.val) ⦄ :=
  @parser.jsx_delimiter.parse_jsx_closing_fragment_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_namespaced_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_word.parse_jsx_namespaced_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_namespaced_name ctx q.pos.val) ⦄ :=
  @parser.jsx_word.parse_jsx_namespaced_name_spec

open Spec.TypeScript in
theorem coverage.parse_jsx_attribute_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx_word.parse_jsx_attribute_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsx_attribute_name ctx q.pos.val) ⦄ :=
  @parser.jsx_word.parse_jsx_attribute_name_spec

open Spec.TypeScript in
theorem coverage.parse_literal_type : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.literal_type.parse_literal_type src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .literal_type ctx q.pos.val) ⦄ :=
  @parser.literal_type.parse_literal_type_spec

open Spec.TypeScript in
theorem coverage.parse_readonly_modifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.signed.parse_readonly_modifier src s q ⦃ r out =>
      parser.full.AtPost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .readonly_modifier ctx q.pos.val) ⦄ :=
  @parser.signed.parse_readonly_modifier_spec

open Spec.TypeScript in
theorem coverage.parse_optional_modifier : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.signed.parse_optional_modifier src s q ⦃ r out =>
      parser.full.AtPost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .optional_modifier ctx q.pos.val) ⦄ :=
  @parser.signed.parse_optional_modifier_spec

open Spec.TypeScript in
theorem coverage.parse_jsdoc_namepath_type : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsdoc_path.parse_jsdoc_namepath_type src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsdoc_namepath_type ctx q.pos.val) ⦄ :=
  @parser.jsdoc_path.parse_jsdoc_namepath_type_spec

open Spec.TypeScript in
theorem coverage.parse_this_type : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.type_word.parse_this_type src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .this_type ctx q.pos.val) ⦄ :=
  @parser.type_word.parse_this_type_spec

open Spec.TypeScript in
theorem coverage.parse_async_arrow_head : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.type_word.parse_async_arrow_head src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .async_arrow_head ctx q.pos.val) ⦄ :=
  @parser.type_word.parse_async_arrow_head_spec

open Spec.TypeScript in
theorem coverage.parse_keyword_type : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.type_word.parse_keyword_type src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .keyword_type ctx q.pos.val) ⦄ :=
  @parser.type_word.parse_keyword_type_spec

open Spec.TypeScript in
theorem coverage.parse_namespace_import : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.namespace_word.parse_namespace_import src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .namespace_import ctx q.pos.val) ⦄ :=
  @parser.namespace_word.parse_namespace_import_spec

open Spec.TypeScript in
theorem coverage.parse_namespace_export : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.namespace_word.parse_namespace_export src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .namespace_export ctx q.pos.val) ⦄ :=
  @parser.namespace_word.parse_namespace_export_spec

open Spec.TypeScript in
theorem coverage.parse_module_export_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named.parse_module_export_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .module_export_name ctx q.pos.val) ⦄ :=
  @parser.named.parse_module_export_name_spec

open Spec.TypeScript in
theorem coverage.parse_namespace_segment : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named.parse_namespace_segment src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .namespace_segment ctx q.pos.val) ⦄ :=
  @parser.named.parse_namespace_segment_spec

open Spec.TypeScript in
theorem coverage.parse_single_parameter : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named.parse_single_parameter src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .single_parameter ctx q.pos.val) ⦄ :=
  @parser.named.parse_single_parameter_spec

open Spec.TypeScript in
theorem coverage.parse_property_access : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.named.parse_property_access src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .property_access ctx q.pos.val) ⦄ :=
  @parser.named.parse_property_access_spec

open Spec.TypeScript in
theorem coverage.parse_automatic_semicolon : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : s.log.Valid),
    parser.terminator.parse_automatic_semicolon src s q ⦃ r out =>
      parser.terminator.TermPost s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .automatic_semicolon ctx q.pos.val) ⦄ :=
  @parser.terminator.parse_automatic_semicolon_spec

open Spec.TypeScript in
theorem coverage.parse_for_separator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : s.log.Valid),
    parser.terminator.parse_for_separator src s q ⦃ r out =>
      parser.terminator.TermPost s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .for_separator ctx q.pos.val) ⦄ :=
  @parser.terminator.parse_for_separator_spec

open Spec.TypeScript in
theorem coverage.parse_terminator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : s.log.Valid),
    parser.terminator.parse_terminator src s q ⦃ r out =>
      parser.terminator.TermPost s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .terminator ctx q.pos.val) ⦄ :=
  @parser.terminator.parse_terminator_spec

open Spec.TypeScript in
theorem coverage.parse_do_while_terminator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : s.log.Valid),
    parser.terminator.parse_do_while_terminator src s q ⦃ r out =>
      parser.terminator.TermPost s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .do_while_terminator ctx q.pos.val) ⦄ :=
  @parser.terminator.parse_do_while_terminator_spec

open Spec.TypeScript in
theorem coverage.parse_type_member_terminator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : s.log.Valid),
    parser.terminator.parse_type_member_terminator src s q ⦃ r out =>
      parser.terminator.TermPost s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .type_member_terminator ctx q.pos.val) ⦄ :=
  @parser.terminator.parse_type_member_terminator_spec

open Spec.TypeScript in
theorem coverage.parse_empty_statement : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_empty_statement src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .empty_statement ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_empty_statement_spec

open Spec.TypeScript in
theorem coverage.parse_semicolon_element : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_semicolon_element src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .semicolon_element ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_semicolon_element_spec

open Spec.TypeScript in
theorem coverage.parse_rest_binding : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_rest_binding src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .rest_binding ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_rest_binding_spec

open Spec.TypeScript in
theorem coverage.parse_rest_parameter : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_rest_parameter src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .rest_parameter ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_rest_parameter_spec

open Spec.TypeScript in
theorem coverage.parse_jsdoc_all_type : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_jsdoc_all_type src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .jsdoc_all_type ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_jsdoc_all_type_spec

open Spec.TypeScript in
theorem coverage.parse_definite_assignment : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_definite_assignment src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .definite_assignment ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_definite_assignment_spec

open Spec.TypeScript in
theorem coverage.parse_assignment_operator : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.punctuation.parse_assignment_operator src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .assignment_operator ctx q.pos.val) ⦄ :=
  @parser.punctuation.parse_assignment_operator_spec

open Spec.TypeScript in
theorem coverage.parse_this_expression : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_this_expression src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .this_expression ctx q.pos.val) ⦄ :=
  @parser.primary.parse_this_expression_spec

open Spec.TypeScript in
theorem coverage.parse_super_keyword : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_super_keyword src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .super_keyword ctx q.pos.val) ⦄ :=
  @parser.primary.parse_super_keyword_spec

open Spec.TypeScript in
theorem coverage.parse_private_name : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_private_name src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .private_name ctx q.pos.val) ⦄ :=
  @parser.primary.parse_private_name_spec

open Spec.TypeScript in
theorem coverage.parse_literal : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.primary.parse_literal src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .literal ctx q.pos.val) ⦄ :=
  @parser.primary.parse_literal_spec

open Spec.TypeScript in
theorem coverage.parse_super_expression : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.keyword_head.parse_super_expression src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .super_expression ctx q.pos.val) ⦄ :=
  @parser.keyword_head.parse_super_expression_spec

open Spec.TypeScript in
theorem coverage.parse_import_head : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.keyword_head.parse_import_head src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .import_head ctx q.pos.val) ⦄ :=
  @parser.keyword_head.parse_import_head_spec

open Spec.TypeScript in
theorem coverage.parse_identifier_or_keyword : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.keyword_head.parse_identifier_or_keyword src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .identifier_or_keyword ctx q.pos.val) ⦄ :=
  @parser.keyword_head.parse_identifier_or_keyword_spec

open Spec.TypeScript in
theorem coverage.parse_meta_property : ∀ (src : Slice U8) (s : parser.full.Parser)
    (q : parser.full.Request) (ctx : Initial.Context) (_ : ctx.mode = specMode s.mode)
    (_ : q.context = parser.full.project ctx) (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.keyword_head.parse_meta_property src s q ⦃ r out =>
      parser.full.NodePost (specSource src) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val .meta_property ctx q.pos.val) ⦄ :=
  @parser.keyword_head.parse_meta_property_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_type_parameter : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_type_parameter src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .type_parameter (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_type_parameter_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parser_take : ∀ (s : parser.Parser) (src : Slice U8) (pos : Usize)
    (goal : token.Goal) (kind : token.TokenKind) (_ : s.log.Valid) (owner : Rule) (call : Call Value),
    parser.Parser.take s src pos goal kind ⦃ r out =>
      parser.Post true (fun span => span.stop.val) (fun _ span t => t.span = specSpan span ∧
        pos.val < span.stop.val ∧ span.stop.val ≤ (specSource src).length) s r out
        (eval (specSource src) call (.root (specMode s.mode)) pos.val
          (.tok (owner := owner) (specGoal goal) (specTokenKind kind))) ⦄ :=
  @parser.Parser.parser_take_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_type_parameters : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_type_parameters src s pos depth ⦃ r out =>
      parser.DelimitedPost (specSource src) true s r out
        (run grammar (specSource src) depth.val .type_parameters (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_type_parameters_spec

theorem coverage.preceding_line_break : ∀ (t : token.Token),
    token.Token.preceding_line_break t ⦃ r => r = (specToken t).precedingLineBreak ⦄ :=
  @token.Token.preceding_line_break_spec

theorem coverage.accepts : ∀ (role : name_role.NameRole) (kind : token.TokenKind),
    role.accepts kind ⦃ r => r = (specNameRole role).accepts (specTokenKind kind) ⦄ :=
  @name_role.NameRole.accepts_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.look_same_line : ∀ (src : Slice U8) (pos : Usize) (mode : token.Mode)
    (want : parser.Terminal) (owner : Rule) (call : Call Value),
    parser.look_same_line src pos mode want ⦃ found =>
      eval (owner := owner) (specSource src) call (.root (specMode mode)) pos.val
        (.look (.guard (fun _ t => !t.precedingLineBreak)
          (.tok (specGoal want.goal) (specTokenKind want.kind)))) =
        if found then .hit () pos.val {} else .fail .miss ⦄ :=
  @parser.look_same_line_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_type : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_type src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .type (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_type_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_type_arguments : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_type_arguments src s pos depth ⦃ r out =>
      parser.DelimitedPost (specSource src) true s r out
        (run grammar (specSource src) depth.val .type_arguments (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_type_arguments_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_annotation : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_annotation src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .annotation (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_annotation_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_parameter_list : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.types.parse_parameter_list src s pos depth ⦃ r out =>
      parser.DelimitedPost (specSource src) true s r out
        (run grammar (specSource src) depth.val .parameter_list (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.types.parse_parameter_list_spec

open Spec.TypeScript.Initial parser in
theorem coverage.cut : ∀ {A B : Type} {c : Bool} {last : A → Nat} {rel : Parser → A → B → Prop}
    {s t : Parser} {r : Outcome A} {ans : Reply B} (pos : Usize)
    (_ : Post c last rel s r t ans),
    error.cut r pos ⦃ r' => Post true last rel s r' t (cutReply pos.val ans) ⦄ :=
  @parser.cut_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.arrow_head : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.head.arrow_head src s pos depth ⦃ r out =>
      parser.Post true (fun p => p.arrow.stop.val) (parser.head.ArrowRel (specSource src)) s r out
        (eval (specSource src) (run grammar (specSource src) depth.val)
          (.root (specMode s.mode)) pos.val Initial.arrowHead) ⦄ :=
  @parser.head.arrow_head_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.call_head : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.head.call_head src s pos depth ⦃ r out =>
      parser.Post true (fun p => p.left.stop.val) (parser.head.CallRel (specSource src)) s r out
        (eval (specSource src) (run grammar (specSource src) depth.val)
          (.root (specMode s.mode)) pos.val Initial.callHead) ⦄ :=
  @parser.head.call_head_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.primary_atom : ∀ (src : Slice U8) (s : parser.Parser) (pos : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max) (call : Call Value),
    parser.atom.primary_atom src s pos ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (eval (specSource src) call (.root (specMode s.mode)) pos.val Initial.primaryAtom) ⦄ :=
  @parser.atom.primary_atom_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.property_name : ∀ (src : Slice U8) (s : parser.Parser) (pos : Usize)
    (goal : token.Goal) (_ : s.log.Valid) (_ : U32.max < Usize.max) (owner : Rule) (call : Call Value),
    parser.atom.property_name src s pos goal ⦃ r out =>
      parser.NodePost (specSource src) s r out (eval (specSource src) call (.root (specMode s.mode)) pos.val
        (Initial.propertyName (r := owner) (specGoal goal))) ⦄ :=
  @parser.atom.property_name_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_expression : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.expression.parse_expression src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .expression (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.expression.parse_expression_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_conditional_expression : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.expression.parse_conditional_expression src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .conditional_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.expression.parse_conditional_expression_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_assignment_expression : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.expression.parse_assignment_expression src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .assignment_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.expression.parse_assignment_expression_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_concise_body : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.expression.parse_concise_body src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .concise_body (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.expression.parse_concise_body_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_arrow_function : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.expression.parse_arrow_function src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .arrow_function (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.expression.parse_arrow_function_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_shift : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.binary.parse_shift src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .shift (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.binary.parse_shift_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_multiplicative : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.binary.parse_multiplicative src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .multiplicative (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.binary.parse_multiplicative_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_primary_expression : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.postfix.parse_primary_expression src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .primary_expression (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.postfix.parse_primary_expression_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_left_hand_side : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.postfix.parse_left_hand_side src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .left_hand_side (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.postfix.parse_left_hand_side_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_jsx_attribute : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx.parse_jsx_attribute src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .jsx_attribute (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.jsx.parse_jsx_attribute_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_jsx_self_closing_element : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.jsx.parse_jsx_self_closing_element src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .jsx_self_closing_element (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.jsx.parse_jsx_self_closing_element_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_variable_statement : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.«variable».parse_variable_statement src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .variable_statement (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.«variable».parse_variable_statement_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_statement : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.statement.parse_statement src s pos depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (run grammar (specSource src) depth.val .statement (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.statement.parse_statement_spec

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_file : ∀ (src : Slice U8) (s : parser.Parser) (pos depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.file.parse_file src s pos depth ⦃ r out =>
      parser.Post true (fun xs => xs.span.stop.val) (parser.ItemsRel (specSource src)) s r out
        (run grammar (specSource src) depth.val .file (.root (specMode s.mode)) pos.val) ⦄ :=
  @parser.file.parse_file_spec

theorem coverage.end_of_file : ∀ (src : Slice U8) (s : parser.Parser) (pos : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.file.end_of_file src s pos ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (parser.file.eofReply (specSource src) (specMode s.mode) pos.val) ⦄ :=
  @parser.file.end_of_file_spec

open Spec.TypeScript in
theorem coverage.first_keyword_escape : ∀ (src : Slice U8) {a : tree.Arena}
    {id : tree.NodeId} {v : Initial.Node} (_ : parser.Means (specSource src) a id v),
    parser.keyword.first_keyword_escape src a id ⦃ r =>
      r.map (·.val) = Initial.firstKeywordEscape (specSource src) v ⦄ :=
  @parser.keyword.first_keyword_escape_spec

theorem coverage.run_file : ∀ (src : Slice U8) (s : parser.Parser) (depth : Usize)
    (_ : s.log.Valid) (_ : U32.max < Usize.max),
    parser.file.run_file src s depth ⦃ r out =>
      parser.NodePost (specSource src) s r out
        (Spec.TypeScript.Initial.parse (specSource src) (specMode s.mode) depth.val) ⦄ :=
  @parser.file.run_file_spec

theorem coverage.parse : ∀ (src : Slice U8) (mode : token.Mode) (_ : U32.max < Usize.max),
    parser.file.parse src mode ⦃ r => parser.file.ParsePost src mode r ⦄ :=
  @parser.file.parse_spec

open Spec.TypeScript in
theorem coverage.syntax_keywords_plain : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (t : tree.Tree) (_ : parser.file.parse src mode = ok (.Ok t)),
    ∃ root, parser.Means (specSource src) t.arena t.root root ∧
      ∀ n ∈ root.preorder, ∀ (id : IdentifierName) (w : Word),
        identifierName (specSource src) n.span.start = .ok (some id) →
        lookupWord id.value = some w → n.kind.syntaxKeyword = some w.kind →
        id.fixed = false ∧ id.braced = false :=
  @parser.file.syntax_keywords_plain

theorem coverage.trace_rebuilds_source : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (t : tree.Tree) (_ : parser.file.parse src mode = ok (.Ok t)),
    Spec.TypeScript.rebuild (specSource src) (t.log.tokens.map specToken) = specSource src :=
  @parser.file.trace_rebuilds_source

theorem coverage.trace_adjacent : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (t : tree.Tree) (_ : parser.file.parse src mode = ok (.Ok t))
    (pre rest : List token.Token) (a b : token.Token) (_ : t.log.tokens = pre ++ a :: b :: rest),
    a.kind ≠ .Eof ∧ scanner.scan src a.span.stop b.goal mode = ok (.Ok b) ∧
      (b.goal = .JsxChild → b.span.start = a.span.stop ∧ b.leading.val = []) :=
  @parser.file.trace_adjacent

theorem coverage.malformed_utf8 : ∀ (src : Slice U8) (mode : token.Mode) (pos : Nat),
    Spec.TypeScript.Utf8Prefix (specSource src) 0 pos →
    Spec.TypeScript.sourceCharacter (specSource src) pos = .error ⟨.invalidUtf8, pos⟩ →
    ∃ p : Usize, p.val = pos ∧
      parser.file.parse src mode = ok (.Err (.Lexical (.InvalidUtf8 p))) ∧
      checked.parse_checked src mode = ok (.Err (.Parse (.Lexical (.InvalidUtf8 p)))) :=
  @parser.file.malformed_utf8

theorem coverage.parse_total : ∀ (src : Slice U8) (mode : token.Mode) (_ : U32.max < Usize.max),
    ∃ r, parser.file.parse src mode = ok r ∧ parser.file.ParsePost src mode r :=
  @parser.file.parse_total

open Spec.TypeScript in
theorem coverage.parse_file_limits : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max),
    parser.file.parse src mode ⦃ r =>
      (r = .Err .TooLarge → parser.file.CapacityLimit src mode) ∧
      (r = .Err .Exhausted →
        Initial.parse (specSource src) (specMode mode) parser.file.MAX_DEPTH.val = .fail .exhausted ∧
        parser.file.MAX_DEPTH.val < Initial.fuel (specSource src)) ⦄ :=
  @parser.file.parse_file_limits

open Spec.TypeScript Spec.TypeScript.Initial in
theorem coverage.parse_file_correct : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (_ : parser.file.FileRoom src mode)
    (_ : Initial.parse (specSource src) (specMode mode) parser.file.MAX_DEPTH.val ≠ .fail .exhausted),
    parser.file.parse src mode ⦃ r =>
      parser.file.FileResult (specSource src) (parseFile (specSource src) (specMode mode)) r ⦄ :=
  @parser.file.parse_file_correct

open Spec.TypeScript parser.full in
theorem coverage.check_switch : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.flow.check_switch src x h info ⦃ r =>
      r.map specSpan = Full.AbruptCheck.duplicate.run f.env ⟨n, path⟩ ⦄ :=
  @check.flow.check_switch_spec

open Spec.TypeScript parser.full in
theorem coverage.check_throw : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.flow.check_throw x h info ⦃ r =>
      r.map specSpan = Full.AbruptCheck.lineBreak.run f.env ⟨n, path⟩ ⦄ :=
  @check.flow.check_throw_spec

open Spec.TypeScript parser.full in
theorem coverage.check_control_flow : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.flow.check_control_flow src x h s ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.flow.check_control_flow_spec

open Spec.TypeScript parser.full in
theorem coverage.check_labels : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs) {control : check.flow.Control}
    (_ : control.Rel f.env ⟨n, Full.CheckCursor.path fs⟩),
    check.flow.check_labels src x h s control ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.flow.check_labels_spec

open Spec.TypeScript parser.full in
theorem coverage.check_loop_head : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.loop_head.check_loop_head src x h info s ⦃ r => r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.loop_head.check_loop_head_spec

open Spec.TypeScript parser.full in
theorem coverage.check_assignment_target : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.write.check_assignment_target src x h s ⦃ r => r.Rel
      (Full.WriteCheck.invalid.run f.env ⟨n, Full.CheckCursor.path fs⟩)
      (Full.WriteCheck.optional.run f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  @check.write.check_assignment_target_spec

open Spec.TypeScript parser.full in
theorem coverage.check_update_target : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.write.check_update_target src x h info ⦃ r => r.Rel
      (Full.WriteCheck.badUpdate.run f.env ⟨n, path⟩)
      (Full.WriteCheck.optionalUpdate.run f.env ⟨n, path⟩) ⦄ :=
  @check.write.check_update_target_spec

open Spec.TypeScript parser.full in
theorem coverage.check_loop_target : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.reference.check_loop_target src x h info ⦃ r => r.Rel
      (Full.LoopCheck.invalid.run f.env ⟨n, path⟩) (Full.LoopCheck.optional.run f.env ⟨n, path⟩) ⦄ :=
  @check.reference.check_loop_target_spec

open Spec.TypeScript parser.full in
theorem coverage.check_operator_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.operator.check_operator_check src x h info s ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.operator.check_operator_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_meta_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.meta.check_meta_check src x h info s ⦃ r =>
      r.view = Full.MetaCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.meta.check_meta_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_private_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.private_check.check_private_check src x h info s ⦃ r =>
      r.view = Full.PrivateCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.private_check.check_private_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_await_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.suspension.check_await_check src x h info s ⦃ r =>
      r.view = Full.SuspensionCheck.waitRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.suspension.check_await_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_yield_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.suspension.check_yield_check src x h info ⦃ r =>
      r.map specSpan = Full.SuspensionCheck.yielded.run f.env ⟨n, path⟩ ⦄ :=
  @check.suspension.check_yield_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_parameter_default : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.suspension.check_parameter_default src x h info s ⦃ r =>
      r.view = Full.SuspensionCheck.defaultRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.suspension.check_parameter_default_spec

open Spec.TypeScript parser.full in
theorem coverage.check_rest_pattern : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.pattern.check_rest_pattern src x h info s ⦃ r =>
      r.view = Full.PatternCheck.restRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.pattern.check_rest_pattern_spec

open Spec.TypeScript parser.full in
theorem coverage.check_spread_pattern : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.pattern.check_spread_pattern src x h info s ⦃ r =>
      r.view = Full.PatternCheck.spreadRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.pattern.check_spread_pattern_spec

open Spec.TypeScript parser.full in
theorem coverage.check_variable_context : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.variable_context.check_variable_context src x h info s ⦃ r =>
      r.view = Full.ResourceCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.variable_context.check_variable_context_spec

open Spec.TypeScript parser.full in
theorem coverage.check_variable_list : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection src x).Path s fs),
    check.variable_list.check_variable_list x h info s ⦃ r =>
      r.view = Full.VariableCheck.shapeRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.variable_list.check_variable_list_spec

open Spec.TypeScript parser.full in
theorem coverage.check_variable_binding : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.variable_binding.check_variable_binding src x h info s ⦃ r =>
      r.view = Full.VariableCheck.bindingRuns f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.variable_binding.check_variable_binding_spec

open Spec.TypeScript parser.full in
theorem coverage.check_super_check : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection src x).Path s fs),
    check.super_check.check_super_check x h info s ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.super_check.check_super_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_generic_parameter : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.generic_parameter.check_generic_parameter src x h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceGenericParameter.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.generic_parameter.check_generic_parameter_spec

open Spec.TypeScript parser.full in
theorem coverage.check_reserved_type_name : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.reserved_type_name.check_reserved_type_name src x h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceReservedTypeName.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.reserved_type_name.check_reserved_type_name_spec

open Spec.TypeScript parser.full in
theorem coverage.check_angle_list : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.angle_list.check_angle_list src x h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceAngleList.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.angle_list.check_angle_list_spec

open Spec.TypeScript parser.full in
theorem coverage.check_tuple_check : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.tuple.check_tuple_check x h info ⦃ r =>
      r.required.map specSpan = Full.TupleCheck.required.run f.env ⟨n, path⟩ ∧
      r.repeated.map specSpan = Full.TupleCheck.repeated.run f.env ⟨n, path⟩ ∧
      r.after_rest.map specSpan = Full.TupleCheck.afterRest.run f.env ⟨n, path⟩ ∧
      r.optional_rest.map specSpan = Full.TupleCheck.optional.run f.env ⟨n, path⟩ ∧
      r.trailing.map specSpan = Full.TupleCheck.trailing.run f.env ⟨n, path⟩ ∧
      r.misplaced.map specSpan = Full.TupleCheck.misplaced.run f.env ⟨n, path⟩ ⦄ :=
  @check.tuple.check_tuple_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_type_context : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.type_context.check_type_context src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceTypeContext.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.type_context.check_type_context_spec

open Spec.TypeScript parser.full in
theorem coverage.check_predicate_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.predicate_check.check_predicate_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoicePredicateCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.predicate_check.check_predicate_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_type_operator_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.type_operator_check.check_type_operator_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceTypeOperatorCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.type_operator_check.check_type_operator_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_index_check : ∀ {src : Source} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : file.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection src file).Path s fs),
    check.index.check_index_check file h info s ⦃ d => d.Rel (Full.IndexCheck.result
      ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  @check.index.check_index_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_parameter_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.parameter_check.check_parameter_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceParameterCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.parameter_check.check_parameter_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_receiver_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.receiver_check.check_receiver_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceReceiverCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.receiver_check.check_receiver_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_parameter_property : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.parameter_property.check_parameter_property src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceParameterProperty.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.parameter_property.check_parameter_property_spec

open Spec.TypeScript parser.full in
theorem coverage.check_accessor_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.accessor_check.check_accessor_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceAccessorCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.accessor_check.check_accessor_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_constructor_check : ∀ {src : Source} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : file.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (env : Full.CheckEnv)
    (path : List Full.Ancestor),
    check.constructor_check.plan.check_constructor_check file h info ⦃ r => check_stack.AllHits r
      (Full.ChoiceConstructorCheck.group.entries.filterMap (Full.SyntaxCheck.issue env ⟨n, path⟩)) ⦄ :=
  @check.constructor_check.plan.check_constructor_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_method_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.method_check.check_method_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceMethodCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.method_check.check_method_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_generator_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    (do let method ← check.method_check.check_method_check src file h info s; check.generator_check.check_generator_check file h info s method) ⦃ r => check_stack.AllHits r
      (Full.ChoiceGeneratorCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.generator_check.check_generator_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_heritage_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.heritage_check.check_heritage_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceHeritageCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.heritage_check.check_heritage_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_decorator_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.decorator_check.check_decorator_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceDecoratorCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.decorator_check.check_decorator_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_modifier_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.modifier_check.check_modifier_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceModifierCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.modifier_check.check_modifier_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_member_modifier : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.member_modifier.check_member_modifier src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceMemberModifier.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.member_modifier.check_member_modifier_spec

open Spec.TypeScript parser.full in
theorem coverage.check_module_placement : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.module_placement.check_module_placement src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceModulePlacement.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.module_placement.check_module_placement_spec

open Spec.TypeScript parser.full in
theorem coverage.check_ambient_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.ambient_check.check_ambient_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceAmbientCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.ambient_check.check_ambient_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_namespace_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.namespace_check.check_namespace_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceNamespaceCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.namespace_check.check_namespace_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_import_clause_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.import_clause_check.check_import_clause_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceImportClauseCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.import_clause_check.check_import_clause_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_dynamic_name : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.dynamic_name.check_dynamic_name src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceDynamicName.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.dynamic_name.check_dynamic_name_spec

open Spec.TypeScript parser.full in
theorem coverage.check_form_check : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.form_check.check_form_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceFormCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.form_check.check_form_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_import_argument : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.import_argument.check_import_argument src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceImportArgument.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.import_argument.check_import_argument_spec

open Spec.TypeScript parser.full in
theorem coverage.check_directives : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.directives.check_directives src x h info s ⦃ r =>
      r.view = Full.DirectiveCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.directives.check_directives_spec

open Spec.TypeScript parser.full in
theorem coverage.check_strict_names : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.strict_names.check_strict_names src x h info s ⦃ r =>
      r.view = Full.StrictCheck.result f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.strict_names.check_strict_names_spec

open Spec.TypeScript parser.full in
theorem coverage.check_fields : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.field_check.check_fields src x h info s ⦃ r =>
      check_stack.AllHits r.problem (Full.ChoiceFieldCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      r.initializer.map specSpan =
        Full.Fields.unassigned.run f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.field_check.check_fields_spec

open Spec.TypeScript parser.full in
theorem coverage.check_objects : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.object_check.check_objects src x h info s ⦃ r =>
      r.cover.map specSpan = Full.Objects.cover.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      check_stack.AllHits r.problem (Full.ChoiceObjectCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      r.optional.map specSpan = Full.Objects.optional.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.definite.map specSpan = Full.Objects.definite.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.private_name.map specSpan =
        Full.Objects.privateName.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.bigint_name.map specSpan =
        Full.Objects.bigintName.run f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      r.computed_comma.map specSpan =
        Full.Objects.computed.run f.env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  @check.object_check.check_objects_spec

open Spec.TypeScript parser.full in
theorem coverage.check_class_member_check : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.class_member_check.check_class_member_check src x h info s ⦃ r =>
      check_stack.AllHits r (Full.ChoiceClassMemberCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.class_member_check.check_class_member_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_overload_check : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs)
    (entry : Option check_stack.Siblings) (_ : ∀ e, entry = some e → e.Valid src x),
    check.overload_check.check_overload_check src x h s entry ⦃ r =>
      check_stack.AllHits r (Full.ChoiceOverloadCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.overload_check.check_overload_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_class_private : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.class_private.check_class_private src x h info s ⦃ r =>
      check_stack.AllHits r (Full.ChoiceClassPrivate.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.class_private.check_class_private_spec

open Spec.TypeScript parser.full in
theorem coverage.check_ambient_module_check : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.ambient_module_check.check_ambient_module_check src x h info s ⦃ r =>
      check_stack.AllHits r (Full.ChoiceAmbientModuleCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.ambient_module_check.check_ambient_module_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_attribute_check : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs),
    check.attribute_check.check_attribute_check src x h info s ⦃ r =>
      check_stack.AllHits r (Full.ChoiceAttributeCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ :=
  @check.attribute_check.check_attribute_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_jsdoc_type_check : ∀ {src : Slice U8} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.jsdoc_type_check.check_jsdoc_type_check src x h info ⦃ r => check_stack.AllHits r
      (Full.JSDocCheck.entries.filterMap (Full.SyntaxCheck.issue f.env ⟨n, path⟩)) ⦄ :=
  @check.jsdoc_type_check.check_jsdoc_type_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_enum_member_check : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n),
    check.check_enum_member_check x h ⦃ r => r.map specSpan = n.privateEnumName ⦄ :=
  @check.check_enum_member_check_spec

open Spec.TypeScript parser.full in
theorem coverage.attribute_problem : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n),
    check.attribute.attribute_problem src x h ⦃ r =>
      check.attribute.report r = Full.AttributeCheck.result (specSource src) n ⦄ :=
  @check.attribute.attribute_problem_spec

open Spec.TypeScript parser.full in
theorem coverage.check_jsx_check : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n) (path : List Full.Ancestor),
    check.dialect.check_jsx_check src x h ⦃ r =>
      r.duplicate.map specSpan = Full.DialectCheck.duplicate.run f.env ⟨n, path⟩ ∧
      r.empty.map specSpan = Full.DialectCheck.empty.run f.env ⟨n, path⟩ ∧
      r.comma.map specSpan = Full.DialectCheck.comma.run f.env ⟨n, path⟩ ⦄ :=
  @check.dialect.check_jsx_check_spec

open Spec.TypeScript parser.full in
theorem coverage.check_angle_check : ∀ {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_ : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At src x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor)
    (a : check.dialect.Angle),
    check.dialect.check_angle_check x h info a ⦃ r => r.map specSpan = a.entry.run f.env ⟨n, path⟩ ⦄ :=
  @check.dialect.check_angle_check_spec

open Spec.TypeScript parser.full in
theorem coverage.full_check_candidates : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) {s : check_stack.Stack}
    {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) x).Path s fs)
    (entry : Option check_stack.Siblings) (_ : ∀ e, entry = some e → e.Valid src x),
    checked.Suite.candidates ⟨src, x⟩ h info s entry ⦃ r =>
      r.Rel f.env ⟨n, Full.CheckCursor.path fs⟩ ∧
      ∃ tail, check_stack.Winner r.leaves.dialect tail ∧ tail.toList =
        (Full.rankedChecks Full.DialectCheck.active).filterMap
          (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  @parser.full.checked.full_check_candidates_spec

open Spec.TypeScript parser.full in
theorem coverage.check_regex : ∀ (src : Slice U8) {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) x h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n) (path : List Full.Ancestor),
    check.regex.check_regex src x h info ⦃ r => check_stack.Winner r
      (Full.visitBest check.regex.log.entries f.env none ⟨n, path⟩) ⦄ :=
  @check.regex.check_regex_spec

open Spec.TypeScript parser.full in
theorem coverage.full_check_run : ∀ (src : Slice U8) (x : source_file.SourceFile) (limit : Usize)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : Full.parseFile (specSource src) kind.spec = .ok f)
    (_ : x.Valid (specSource src) kind f),
    parser.full.checked.run src x limit ⦃ r => check_stack.CheckedPost limit.val f
      (Full.parseChecked (specSource src) kind.spec) r ⦄ :=
  @parser.full.checked.full_check_run_spec

open Spec.TypeScript parser.full in
theorem coverage.full_check_limit : ∀ (src : Slice U8) (x : source_file.SourceFile)
    (limit : Usize) {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : x.Valid (specSource src) kind f),
    parser.full.checked.run src x limit ⦃ r =>
      (∃ best, r = .Ok best ∧ check_stack.Winner best f.check) ↔
        ∀ v ∈ f.tree.visits [], v.path.length ≤ limit.val ⦄ :=
  @parser.full.checked.full_check_limit

theorem coverage.full_check_read : ∀ (src : Slice U8) (kind : parser.full.file.FileKind)
    (depth limit : Usize) (_ : U32.max < Usize.max),
    parser.full.checked.read src kind depth limit ⦃ r =>
      parser.full.checked.ReadPost src kind depth limit r ⦄ :=
  @parser.full.checked.full_check_read_spec

open Spec.TypeScript in
theorem coverage.check_duplicate_jsx_attribute : ∀ (src : Slice U8) {a : tree.Arena}
    {id : tree.NodeId} {v : Initial.Node} (_ : parser.Means (specSource src) a id v),
    check.check_duplicate_jsx_attribute src a id ⦃ r =>
      ∃ offset, r = .Ok offset ∧ offset.map (·.val) =
        Initial.duplicateJsxAttribute (specSource src) v ⦄ :=
  @check.check_duplicate_jsx_attribute_spec

open Spec.TypeScript in
theorem coverage.check_correct : ∀ (src : Slice U8) (file : tree.Tree) {v : Initial.Node}
    (_ : parser.Means (specSource src) file.arena file.root v),
    check.check src file ⦃ r => check.CheckResult (Initial.check (specSource src) v) r ⦄ :=
  @check.check_correct

open Spec.TypeScript in
theorem coverage.check_same_meaning : ∀ (src : Slice U8) (left right : tree.Tree) {v : Initial.Node}
    (_ : parser.Means (specSource src) left.arena left.root v)
    (_ : parser.Means (specSource src) right.arena right.root v),
    check.check src left = check.check src right :=
  @check.check_same_meaning

theorem coverage.parse_checked_ok_iff : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (file : tree.Tree),
    checked.parse_checked src mode = ok (.Ok file) ↔
      parser.file.parse src mode = ok (.Ok file) ∧ check.check src file = ok (.Ok ()) :=
  @checked.parse_checked_ok_iff

open Spec.TypeScript in
theorem coverage.parse_checked_correct : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max) (_ : parser.file.FileRoom src mode)
    (_ : Initial.parse (specSource src) (specMode mode) parser.file.MAX_DEPTH.val ≠ .fail .exhausted),
    checked.parse_checked src mode ⦃ r =>
      checked.CheckedResult (specSource src) (Initial.parseChecked (specSource src) (specMode mode)) r ⦄ :=
  @checked.parse_checked_correct

theorem coverage.parse_checked_total : ∀ (src : Slice U8) (mode : token.Mode)
    (_ : U32.max < Usize.max),
    ∃ r, checked.parse_checked src mode = ok r ∧ checked.CheckedPost src mode r :=
  @checked.parse_checked_total

open Lean in
run_cmd do
  let env ← getEnv
  let checkModule (decl expected : Name) : Elab.Command.CommandElabM Unit := do
    let actual := match env.getModuleIdxFor? decl with
      | some i => env.header.moduleNames[i]!
      | none => env.mainModule
    unless actual == expected do throwError "Expected {decl} in {expected}"
  let registry := Proofs.TypeScript.registeredImplementations
  let tasks := Proofs.TypeScript.registeredObligations
  let mut fullRules : NameSet := {}
  let mut seenImpl : NameSet := {}
  let mut seenProof : NameSet := {}
  let mut seenWitness : NameSet := {}
  for (_, impl) in registry do
    if impl.choices.isEmpty || (seenImpl.contains impl.functionName &&
        !Proofs.TypeScript.shared impl.functionName) then
      throwError "Empty or duplicate implementation {impl.functionName}"
    seenImpl := seenImpl.insert impl.functionName
    let .defnInfo _ ← getConstInfo impl.functionName
      | throwError "{impl.functionName} must be a definition"
    checkModule impl.functionName `SeedbedTypeScript.Funs
  let check (decl expected : Name) : Elab.Command.CommandElabM TheoremVal := do
    let .thmInfo info ← getConstInfo decl | throwError "{decl} must be a theorem"
    checkModule decl expected
    for dep in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected assumption {dep} in {decl}"
    return info
  for (late, task) in tasks do
    if (seenProof.contains task.proofName || seenWitness.contains task.witnessName) &&
        !(task.scope.isSome && task.shared) then
      throwError "Duplicate proof or witness for {task.proofName}"
    seenProof := seenProof.insert task.proofName
    seenWitness := seenWitness.insert task.witnessName
    if let some scope := task.scope then
      let [(_, impl)] := registry.filter (fun (isLate, i) => isLate == late && decide (i.rule = scope.rule))
        | throwError "Missing implementation for {task.proofName}"
      if scope.labels.isEmpty || !(decide scope.labels.Nodup) then
        throwError "Empty or repeated proof scope for {task.proofName}"
      if late || Spec.TypeScript.Full.available scope.rule then
        let key := Name.mkSimple scope.rule.name
        if fullRules.contains key then
          throwError "Duplicate full parser evidence for {scope.rule.name}"
        fullRules := fullRules.insert key
        let expected := (Proofs.TypeScript.ProofScope.full scope.rule).labels
        unless expected.length == scope.labels.length && expected.all scope.labels.contains &&
            expected.length == impl.choices.length do
          throwError "Incomplete full parser scope for {scope.rule.name}"
      unless task.proofName == impl.functionName.appendAfter "_spec" do
        throwError "Expected {task.proofName} to prove {impl.functionName}"
      unless scope.labels.all (fun label => impl.choices.any (fun a => a.val == label)) do
        throwError "Unimplemented alternative in {task.proofName}"
    let p ← check task.proofName task.proofModule
    let w ← check task.witnessName (if late then `Proofs.TypeScript.RecursiveCoverage else env.mainModule)
    if late then
      let some scope := task.scope | throwError "Missing recursive scope for {task.proofName}"
      let owner := mkConst (.str ``Spec.TypeScript.Rule scope.rule.name)
      let fn := mkConst (Proofs.TypeScript.Recursive.implementation scope.rule).functionName
      let expected := mkApp2 (mkConst ``parser.driver.EntrySpec) owner fn
      unless w.type.consumeMData.eqv expected do
        throwError "Wrong full parser witness for {scope.rule.name}"
    unless p.type.consumeMData.eqv w.type.consumeMData do
      throwError "Wrong type for {task.proofName}"
    unless w.value.consumeMData.isConstOf task.proofName do
      throwError "Expected {task.witnessName} to use {task.proofName} directly"
  for r in Spec.TypeScript.allRules do
    unless fullRules.contains (Name.mkSimple r.name) == (Spec.TypeScript.Full.grammar r).isSome do
      throwError "Full parser coverage disagrees with the grammar for {r.name}"

end seedbed_typescript
