import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.AtomExamples

open Initial (Reply ascii run)

private def extended : Node → Option Bool
  | .mk _ .stringLiteral (.derived (.derived (.flag flag .nil))) _ => some flag
  | _ => none

private abbrev Result := Reply (Kind × Span × Flags × Option Bool)

private def result : Reply Node → Result
  | .fail reason => .fail reason
  | .hit n stop tr => .hit (n.kind, n.span, n.flags, extended n) stop tr

private def primary (text : String) : Result :=
  result (run grammar (ascii text) 2 .primary_expression ⟨.ts, { awaitContext := true }⟩ 0)

private def property (text : String) : Result :=
  result (run grammar (ascii text) 2 .property_name ⟨.tsx, { awaitContext := true }⟩ 0)

private def leaf (kind : Kind) (token : TokenKind) (stop : Nat) (labels : List (Rule × String))
    (goal : Goal := .normal) (escapes : TokenFlags := .plain) (braced : Option Bool := none) : Result :=
  .hit (kind, ⟨0, stop⟩, { awaitContext := true }, braced) stop
    ⟨[⟨token, ⟨0, stop⟩, [], goal, escapes⟩], labels.map fun (r, label) => ⟨r, label, 0, stop⟩⟩

example : primary "true" = leaf .trueKeyword .kwTrue 4
    [(.primary_expression, "literal"), (.literal, "true")] := by decide +kernel
example : primary "null" = leaf .nullKeyword .kwNull 4
    [(.primary_expression, "literal"), (.literal, "null")] := by decide +kernel
example : primary "1.5" = leaf .numericLiteral .numericLiteral 3
    [(.primary_expression, "literal"), (.literal, "number")] := by decide +kernel
example : primary "/x/g" = leaf .regularExpressionLiteral .regex 4
    [(.primary_expression, "literal"), (.literal, "regex")] .regex := by decide +kernel
example : primary "this" = leaf .thisKeyword .kwThis 4
    [(.primary_expression, "this"), (.this_expression, "keyword")] := by decide +kernel
example : primary "super.x" = leaf .superKeyword .kwSuper 5
    [(.primary_expression, "super"), (.super_keyword, "token")] := by decide +kernel
example : primary "x" = leaf .identifier .identifier 1
    [(.primary_expression, "name"), (.identifier_reference, "name")] := by decide +kernel
example : primary "#x" = leaf .privateIdentifier .privateIdentifier 2
    [(.primary_expression, "private"), (.private_name, "hash")] := by decide +kernel

example : property "1.5:" = leaf .numericLiteral .numericLiteral 3
    [(.property_name, "number")] := by decide +kernel
example : property "12n" = leaf .bigIntLiteral .bigIntLiteral 3
    [(.property_name, "bigint")] := by decide +kernel
example : property "'\\u{61}'" = leaf .stringLiteral .stringLiteral 8
    [(.property_name, "string")] .normal ⟨false, true⟩ (some true) := by decide +kernel
example : property "#x" = leaf .privateIdentifier .privateIdentifier 2
    [(.property_name, "private"), (.private_name, "hash")] := by decide +kernel

private def word (token : TokenKind) (stop : Nat) (escapes : TokenFlags := .plain) : Result :=
  leaf .identifier token stop [(.property_name, "name"), (.property_identifier, "name")] .normal escapes

example : property "true" = word .kwTrue 4 := by decide +kernel
example : property "null" = word .kwNull 4 := by decide +kernel
example : property "this" = word .kwThis 4 := by decide +kernel
example : property "super" = word .kwSuper 5 := by decide +kernel
example : property "await" = word .kwAwait 5 := by decide +kernel
example : property "\\u0063lass" = word .kwClass 10 ⟨true, false⟩ := by decide +kernel
example : primary "await" = .fail .miss := by decide +kernel
example : primary "\\u0063lass" = .fail (.syntaxError 0) := by decide +kernel
example : property "/x/g" = .fail .miss := by decide +kernel
example : property " /x" = .fail .miss := by decide +kernel
example : primary " /x" = .fail (.lexical ⟨.unterminatedRegex, 1⟩) := by decide +kernel

end Spec.TypeScript.Full.AtomExamples
