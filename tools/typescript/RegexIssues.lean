import Lean.Data.Json
import Spec.TypeScript.Full.CheckRegex

open Lean (Json toJson)
open Spec.TypeScript Spec.TypeScript.Regex

private def code : Fault → Nat
  | .expected => 1005
  | .unexpected => 1508
  | .countMinimum => 1505
  | .countOrder => 1506
  | .repetition => 1507
  | .unknownFlag => 1499
  | .duplicateFlag => 1500
  | .conflictingFlags => 1502
  | .toggleFlag => 1509
  | .emptyModifiers => 1504
  | .groupName => 1514
  | .duplicateName => 1515
  | .referenceSyntax => 1510
  | .unknownName => 1532
  | .unknownIndex => 1533
  | .noCapture => 1534
  | .controlEscape => 1512
  | .identityEscape => 1535
  | .octalEscape => 1487
  | .classOctal => 1536
  | .classDecimal => 1537
  | .legacyUnicode => 1538
  | .hexDigitExpected => 1125
  | .unexpectedEnd => 1126
  | .escapeScalar => 1198
  | .escapeBrace => 1199
  | .endpoint => 1516
  | .reversedRange => 1517
  | .stringComplement => 1518
  | .mixedOperators => 1519
  | .setOperand => 1520
  | .stringAtom => 1511
  | .stringBrace => 1521
  | .doublePunctuator => 1522
  | .nameMissing => 1523
  | .nameInvalid => 1524
  | .valueMissing => 1525
  | .valueInvalid => 1526
  | .loneMissing => 1527
  | .stringProperty => 1528
  | .loneInvalid => 1529
  | .propertyMode => 1530
  | .propertyBraces => 1531

private def priority (f : Fault) : Nat :=
  269 + Full.regexFaults.findIdx (· == f)

private def row (item : Located) : Json :=
  toJson [code item.1, item.2.start, item.2.stop, priority item.1]

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let some src := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "Expected bytes")
    let .ok (some r) := regexpLiteral src 0 | throw (IO.userError "Expected a regex literal")
    unless r.span == ⟨0, src.length⟩ do throw (IO.userError "Unexpected token boundary")
    IO.println (Json.arr ((reports src r).map row).toArray).compress
