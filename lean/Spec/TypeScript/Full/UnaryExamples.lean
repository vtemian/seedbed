import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.UnaryExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 64 .expression ctx 0

private def operatorKind : Node → Option TokenKind
  | .mk _ .prefixUnaryExpression (.token k _ _) _ => some k
  | _ => none

example : (match parse "delete typeof void +-!~x" ⟨.tsx, { awaitContext := true }⟩ with
    | .hit n 24 tr =>
      n.preorder.map Node.kind == [.deleteExpression, .typeOfExpression, .voidExpression,
        .prefixUnaryExpression, .prefixUnaryExpression, .prefixUnaryExpression,
        .prefixUnaryExpression, .identifier] &&
      n.preorder.filterMap operatorKind == [.plus, .minus, .bang, .tilde] &&
      n.preorder.all (fun child => child.flags.awaitContext) &&
      tr.marks.contains ⟨.unary_expression, "typeof", 6, 24⟩
    | _ => false) = true := by decide +kernel

private def power (text : String) (left right : Kind) : Bool :=
  match parse text with
  | .hit (.mk _ .binaryExpression (.child l (.child op (.child r .nil))) _) q _ =>
    q == text.length && l.kind == left && op.kind == .asteriskAsteriskToken && r.kind == right
  | _ => false

example : power "(-a) ** b" .parenthesizedExpression .identifier := by decide +kernel
example : power "x ** -y" .identifier .prefixUnaryExpression := by decide +kernel
example : power "++await ** y" .prefixUnaryExpression .identifier := by decide +kernel
example : power "a ** <T>b" .identifier .typeAssertionExpression := by decide +kernel
example : power "(<T>a) ** b" .parenthesizedExpression .identifier := by decide +kernel

example : (match parse "<A<B>>x" ⟨.ts, { awaitContext := true, yieldContext := true }⟩ with
    | .hit n 7 tr =>
      n.preorder.map Node.kind == [.typeAssertionExpression, .typeReference, .identifier,
        .typeReference, .identifier, .identifier] &&
      n.preorder.map (·.flags.awaitContext) == [true, false, false, false, false, true] &&
      n.preorder.map (·.flags.yieldContext) == [true, false, false, false, false, true] &&
      tr.tokens.map Token.goal == [.normal, .normal, .typeDelimiter, .normal, .typeDelimiter,
        .typeDelimiter, .normal] && tr.marks.contains ⟨.type_assertion, "angle", 0, 7⟩
    | _ => false) = true := by decide +kernel

example : (Initial.run grammar (Initial.ascii "<T>x") 1 .type_assertion (.root .tsx) 0 :
    Initial.Reply Node) = .fail .miss := by rfl

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "-a ** b" 0 := by decide +kernel
example : errorAt "x ** -y ** z" 5 := by decide +kernel
example : errorAt "await ** y" 0 := by decide +kernel
example : errorAt "await++ ** x" 0 := by decide +kernel
example : errorAt "/*x*/ -a ** b" 6 := by decide +kernel
example : errorAt "typeof" 6 := by decide +kernel
example : errorAt "x ** !" 6 := by decide +kernel
example : errorAt "  <T>x ** y" 2 := by decide +kernel
example : errorAt "<T>  ;" 5 := by decide +kernel
example : errorAt "<T>  " 3 := by decide +kernel

end Spec.TypeScript.Full.UnaryExamples
