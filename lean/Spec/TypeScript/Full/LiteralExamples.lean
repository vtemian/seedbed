import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.LiteralExamples

open Initial (Context Reply ascii run)

private def extended : Node → Option Bool
  | .mk _ .stringLiteral (.derived (.derived (.flag flag .nil))) _ => some flag
  | _ => none

private abbrev Result := Reply (Kind × Span × Flags × Option Bool)

private def probe (text : String) (ctx : Context := .root .ts) (pos : Nat := 0)
    (depth : Nat := 1) : Result :=
  match (run grammar (ascii text) depth .literal ctx pos : Reply Node) with
  | .fail reason => .fail reason
  | .hit n stop tr => .hit (n.kind, n.span, n.flags, extended n) stop tr

private def leaf (label : String) (kind : Kind) (token : TokenKind) (span : Span)
    (goal : Goal := .normal) (escapes : TokenFlags := .plain) (flags : Flags := {})
    (braced : Option Bool := none) (pos : Nat := 0) (leading : List Trivia := []) : Result :=
  .hit (kind, span, flags, braced) span.stop
    ⟨[⟨token, span, leading, goal, escapes⟩], [⟨.literal, label, pos, span.stop⟩]⟩

example : probe "null;" = leaf "null" .nullKeyword .kwNull ⟨0, 4⟩ := by decide +kernel

example : probe "x\ntrue;" (.root .tsx) 1 =
    leaf "true" .trueKeyword .kwTrue ⟨2, 6⟩ (pos := 1)
      (leading := [⟨.lineTerminator, ⟨1, 2⟩⟩]) := by decide +kernel

example : probe "false" ⟨.ts, { ambient := true, allowIn := false, awaitContext := true }⟩ =
    leaf "false" .falseKeyword .kwFalse ⟨0, 5⟩
      (flags := { ambient := true, disallowIn := true, awaitContext := true }) := by decide +kernel

example : probe "7.5e2+" (.root .tsx) =
    leaf "number" .numericLiteral .numericLiteral ⟨0, 5⟩ := by decide +kernel

example : probe "0x1_fn" = leaf "bigint" .bigIntLiteral .bigIntLiteral ⟨0, 6⟩ := by decide +kernel

example : probe "'\\u{61}'" (.root .tsx) =
    leaf "string" .stringLiteral .stringLiteral ⟨0, 8⟩ (escapes := ⟨false, true⟩)
      (braced := some true) := by decide +kernel

example : probe "'\\u0061'" =
    leaf "string" .stringLiteral .stringLiteral ⟨0, 8⟩ (escapes := ⟨true, false⟩)
      (braced := some false) := by decide +kernel

example : probe " /=/g;" (.root .tsx) =
    leaf "regex" .regularExpressionLiteral .regex ⟨1, 5⟩ .regex
      (leading := [⟨.space, ⟨0, 1⟩⟩]) := by decide +kernel

example : probe "tr\\u0075e" =
    leaf "true" .trueKeyword .kwTrue ⟨0, 9⟩ (escapes := ⟨true, false⟩) := by decide +kernel

example : probe "\\u{66}alse" (.root .tsx) =
    leaf "false" .falseKeyword .kwFalse ⟨0, 10⟩ (escapes := ⟨false, true⟩) := by decide +kernel

example : probe "nullish" = .fail .miss := by decide +kernel
example : probe "-1" (.root .tsx) = .fail .miss := by decide +kernel
example : probe "" = .fail .miss := by decide +kernel
example : probe " /x" = .fail (.lexical ⟨.unterminatedRegex, 1⟩) := by decide +kernel
example : probe "'\\9'" (.root .tsx) =
    .fail (.lexical ⟨.nonOctalDecimalEscape, 1⟩) := by decide +kernel
example : probe "null" (depth := 0) = .fail .exhausted := by decide +kernel

end Spec.TypeScript.Full.LiteralExamples
