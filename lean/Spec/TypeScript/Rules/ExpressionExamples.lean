import Spec.TypeScript.Rules.Expressions
import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial.ExpressionExamples

private def probe {r} {α : Type} (text : String) (body : Body r α) : Reply α :=
  let src := ascii text
  eval src (run expressionGrammar src 0) (.root .tsx) 0 body

example : (match probe "/x/g" primaryAtom, probe "/x/g" (tok (r := .multiplicative) .slash) with
    | .hit (.mk ⟨0, 4⟩ .regularExpressionLiteral) 4 ⟨[t], [⟨.primary_expression, "regex", 0, 4⟩]⟩,
      .hit s 1 _ => t.goal == .regex && s.goal == .normal && s.kind == .slash
    | _, _ => false) = true := by decide +kernel

example : (match probe " /x" primaryAtom with
    | .fail (.lexical ⟨.unterminatedRegex, 1⟩) => true
    | _ => false) = true := by decide +kernel

example : (match probe "if" primaryAtom with
    | .fail .miss => true
    | _ => false) = true := by decide +kernel

example : (match probe "number" primaryAtom, probe "12" primaryAtom with
    | .hit (.mk _ .identifier) 6 ⟨[t], _⟩, .hit (.mk _ .numericLiteral) 2 _ => t.kind == .kwNumber
    | _, _ => false) = true := by decide +kernel

example : (match probe " 0xAB_CDn" primaryAtom with
    | .hit (.mk ⟨1, 9⟩ .bigIntLiteral) 9 ⟨[t], [⟨.primary_expression, "bigint", 0, 9⟩]⟩ =>
      t.goal == .normal && t.kind == .bigIntLiteral
    | _ => false) = true := by decide +kernel

example : (match probe " '\\uD800'" primaryAtom with
    | .hit (.mk ⟨1, 9⟩ .stringLiteral) 9 ⟨[t], [⟨.primary_expression, "string", 0, 9⟩]⟩ =>
      t.goal == .normal && t.kind == .stringLiteral && t.flags.fixed && !t.flags.braced
    | _ => false) = true := by decide +kernel

example : (match probe "  \"\\9\"" primaryAtom with
    | .fail (.lexical ⟨.nonOctalDecimalEscape, 3⟩) => true
    | _ => false) = true := by decide +kernel

private def propertyToken (text : String) (goal : Goal) : Option (TokenKind × Nat) :=
  let owner := if goal == .jsxTag then Rule.jsx_attribute else .left_hand_side
  match probe text (propertyName (r := owner) goal) with
  | .hit (.mk span .identifier) stop ⟨[t], []⟩ =>
    if span == ⟨0, stop⟩ && t.goal == goal then some (t.kind, stop) else none
  | _ => none

example : propertyToken "if" .jsxTag = some (.kwIf, 2) := by decide +kernel

example : propertyToken "const" .normal = some (.kwConst, 5) := by decide +kernel

example : propertyToken "if-x" .jsxTag = some (.identifier, 4) := by decide +kernel

example : propertyToken "if-x" .normal = some (.kwIf, 2) := by decide +kernel

private def parse (text : String) (mode : Mode := .ts) (depth : Nat := 16) : Reply Node :=
  run expressionGrammar (ascii text) depth .expression (.root mode) 0

example : (match parse "a>>b/c>>d" with
    | .hit (.mk _ (.binaryExpression
        (.mk left (.binaryExpression _ (.mk _ .greaterThanGreaterThanToken)
          (.mk middle (.binaryExpression _ (.mk _ .slashToken) _))))
        (.mk _ .greaterThanGreaterThanToken) _)) 9 _ =>
      left == ⟨0, 6⟩ && middle == ⟨3, 6⟩
    | _ => false) = true := by decide +kernel

example : (match parse "f(ok) / x / g" with
    | .hit (.mk _ (.binaryExpression
        (.mk lhs (.binaryExpression (.mk _ (.callExpression _ none _)) (.mk _ .slashToken) _))
        (.mk _ .slashToken) _)) 13 trace =>
      lhs == ⟨0, 9⟩ && trace.tokens.all (fun t => decide (t.goal = .normal))
    | _ => false) = true := by decide +kernel

example : (match parse "/x/g.test(s)" with
    | .hit (.mk _ (.callExpression (.mk _ (.propertyAccessExpression
        (.mk span .regularExpressionLiteral) _)) none _)) 12 trace =>
      span == ⟨0, 4⟩ && trace.tokens.head?.map Token.goal == some .regex
    | _ => false) = true := by decide +kernel

example : (match parse "/x" with
    | .fail (.lexical ⟨.unterminatedRegex, 0⟩) => true
    | _ => false) = true := by decide +kernel

private def arrow (text : String) (mode : Mode) : Option (Bool × Bool) :=
  match parse text mode with
  | .hit (.mk _ (.arrowFunction types _ (.mk _ .equalsGreaterThanToken) _)) pos trace =>
    if pos = text.length then
      some (types.trailingComma, trace.tokens.any fun t => t.kind == .arrow && t.precedingLineBreak)
    else none
  | _ => none

example : arrow "<T>(x: T) => x" .ts = some (false, false) := by decide +kernel

example : (match parse "<T>(x: T) => x" .tsx with
    | .fail .miss => true
    | _ => false) = true := by decide +kernel

example : arrow "<T,>(x: T) => x" .tsx = some (true, false) := by decide +kernel

example : arrow "<T,>(x: T) => x" .ts = some (true, false) := by decide +kernel

example : arrow "<T,>(x)\n=>x" .tsx = some (true, true) := by decide +kernel

example : (match parse "f" .ts 7 with
    | .hit (.mk _ .identifier) 1 _ => true
    | _ => false) = true := by decide +kernel

example : (match parse "f<T" .ts 7 with
    | .fail .exhausted => true
    | _ => false) = true := by decide +kernel

example : (match parse "f<T" .ts 8 with
    | .hit (.mk _ .identifier) 1 trace =>
      trace.tokens.map Token.kind == [.identifier] && trace.marks.all (fun m => m.stop == 1)
    | _ => false) = true := by decide +kernel

example : (match parse "f<T>(1" with
    | .fail (.syntaxError 6) => true
    | _ => false) = true := by decide +kernel

example : (match parse "f\n<T>\n(x)" with
    | .hit (.mk _ (.callExpression _ (some ts) _)) 9 _ => ts.span == ⟨3, 4⟩
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Initial.ExpressionExamples
