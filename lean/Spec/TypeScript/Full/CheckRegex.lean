import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

private def regexCheck (r : Rule) (alt : Alternative r) (h : Initial.resultKind r = .check)
    (fault : Regex.Fault) : SyntaxCheck :=
  ⟨r, alt, h, fun env _ => do
    let (seen, span) ← env.regexIssue
    guard (seen == fault)
    return span⟩

def regexRule (f : Regex.Fault) : SyntaxCheck :=
  match f with
  | .expected => regexCheck .regex_pattern ⟨"expected", by decide⟩ rfl f
  | .unexpected => regexCheck .regex_pattern ⟨"unexpected", by decide⟩ rfl f
  | .countMinimum => regexCheck .regex_pattern ⟨"minimum", by decide⟩ rfl f
  | .countOrder => regexCheck .regex_pattern ⟨"order", by decide⟩ rfl f
  | .repetition => regexCheck .regex_pattern ⟨"repeat", by decide⟩ rfl f
  | .unknownFlag => regexCheck .regex_flag ⟨"unknown", by decide⟩ rfl f
  | .duplicateFlag => regexCheck .regex_flag ⟨"duplicate", by decide⟩ rfl f
  | .conflictingFlags => regexCheck .regex_flag ⟨"conflict", by decide⟩ rfl f
  | .toggleFlag => regexCheck .regex_flag ⟨"toggle", by decide⟩ rfl f
  | .emptyModifiers => regexCheck .regex_flag ⟨"minus", by decide⟩ rfl f
  | .groupName => regexCheck .regex_group ⟨"name", by decide⟩ rfl f
  | .duplicateName => regexCheck .regex_group ⟨"duplicate_name", by decide⟩ rfl f
  | .referenceSyntax => regexCheck .regex_group ⟨"reference", by decide⟩ rfl f
  | .unknownName => regexCheck .regex_group ⟨"unknown_name", by decide⟩ rfl f
  | .unknownIndex => regexCheck .regex_group ⟨"unknown_index", by decide⟩ rfl f
  | .noCapture => regexCheck .regex_group ⟨"no_capture", by decide⟩ rfl f
  | .controlEscape => regexCheck .regex_escape ⟨"control", by decide⟩ rfl f
  | .identityEscape => regexCheck .regex_escape ⟨"identity", by decide⟩ rfl f
  | .octalEscape => regexCheck .regex_escape ⟨"octal", by decide⟩ rfl f
  | .classOctal => regexCheck .regex_escape ⟨"class_octal", by decide⟩ rfl f
  | .classDecimal => regexCheck .regex_escape ⟨"class_decimal", by decide⟩ rfl f
  | .legacyUnicode => regexCheck .regex_escape ⟨"unicode", by decide⟩ rfl f
  | .hexDigitExpected => regexCheck .regex_escape ⟨"hex", by decide⟩ rfl f
  | .unexpectedEnd => regexCheck .regex_escape ⟨"end", by decide⟩ rfl f
  | .escapeScalar => regexCheck .regex_escape ⟨"scalar", by decide⟩ rfl f
  | .escapeBrace => regexCheck .regex_escape ⟨"brace", by decide⟩ rfl f
  | .endpoint => regexCheck .regex_class ⟨"endpoint", by decide⟩ rfl f
  | .reversedRange => regexCheck .regex_class ⟨"reversed", by decide⟩ rfl f
  | .stringComplement => regexCheck .regex_class ⟨"complement", by decide⟩ rfl f
  | .mixedOperators => regexCheck .regex_class ⟨"mixed", by decide⟩ rfl f
  | .setOperand => regexCheck .regex_class ⟨"operand", by decide⟩ rfl f
  | .stringAtom => regexCheck .regex_class ⟨"string_atom", by decide⟩ rfl f
  | .stringBrace => regexCheck .regex_class ⟨"string_brace", by decide⟩ rfl f
  | .doublePunctuator => regexCheck .regex_class ⟨"reserved", by decide⟩ rfl f
  | .nameMissing => regexCheck .regex_property ⟨"name_missing", by decide⟩ rfl f
  | .nameInvalid => regexCheck .regex_property ⟨"name_invalid", by decide⟩ rfl f
  | .valueMissing => regexCheck .regex_property ⟨"value_missing", by decide⟩ rfl f
  | .valueInvalid => regexCheck .regex_property ⟨"value_invalid", by decide⟩ rfl f
  | .loneMissing => regexCheck .regex_property ⟨"lone_missing", by decide⟩ rfl f
  | .stringProperty => regexCheck .regex_property ⟨"strings", by decide⟩ rfl f
  | .loneInvalid => regexCheck .regex_property ⟨"lone_invalid", by decide⟩ rfl f
  | .propertyMode => regexCheck .regex_property ⟨"mode", by decide⟩ rfl f
  | .propertyBraces => regexCheck .regex_property ⟨"braces", by decide⟩ rfl f

def regexFaults : List Regex.Fault :=
  [.expected, .unexpected, .countMinimum, .countOrder, .repetition, .unknownFlag,
   .duplicateFlag, .conflictingFlags, .toggleFlag, .emptyModifiers, .groupName,
   .duplicateName, .referenceSyntax, .unknownName, .unknownIndex, .noCapture, .controlEscape,
   .identityEscape, .octalEscape, .classOctal, .classDecimal, .legacyUnicode,
   .hexDigitExpected, .unexpectedEnd, .escapeScalar, .escapeBrace, .endpoint, .reversedRange,
   .stringComplement, .mixedOperators, .setOperand, .stringAtom, .stringBrace,
   .doublePunctuator, .nameMissing, .nameInvalid, .valueMissing, .valueInvalid, .loneMissing,
   .stringProperty, .loneInvalid, .propertyMode, .propertyBraces]

theorem regexFaults_complete (f : Regex.Fault) : f ∈ regexFaults := by
  cases f <;> decide +kernel

def regexChecks : List SyntaxCheck := regexFaults.map regexRule

private def sample (s : String) : Option (List (String × Span)) := do
  let .ok file := parseFile (Initial.ascii s) .ts | none
  let found := candidates regexChecks file.env file.tree
  return found.map fun i => (i.alternative.val, i.span)

example : sample "/a/gg" = some [("duplicate", ⟨4, 5⟩)] := by decide +kernel
example : sample "/x/zz" =
    some [("unknown", ⟨3, 4⟩), ("unknown", ⟨4, 5⟩)] := by decide +kernel
example : sample "a / b / g" = some [] := by decide +kernel

end Spec.TypeScript.Full
