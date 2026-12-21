import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ExpressionExamples

private def parse (text : String) (ctx : Initial.Context := .root .ts) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 96 .expression ctx 0

private def walk (text : String) : List (Kind × Span) :=
  match parse text with
  | .hit n stop _ => if stop == text.length then n.preorder.map (fun x => (x.kind, x.span)) else []
  | .fail _ => []

example : walk "(x)" =
    [(.parenthesizedExpression, ⟨0, 3⟩), (.identifier, ⟨1, 2⟩)] := by decide +kernel

example : walk "((x))" =
    [(.parenthesizedExpression, ⟨0, 5⟩), (.parenthesizedExpression, ⟨1, 4⟩),
     (.identifier, ⟨2, 3⟩)] := by decide +kernel

example : walk "(a,b)" =
    [(.parenthesizedExpression, ⟨0, 5⟩), (.binaryExpression, ⟨1, 4⟩),
     (.identifier, ⟨1, 2⟩), (.commaToken, ⟨2, 3⟩), (.identifier, ⟨3, 4⟩)] := by decide +kernel

example : walk "a,b,c" =
    [(.binaryExpression, ⟨0, 5⟩), (.binaryExpression, ⟨0, 3⟩),
     (.identifier, ⟨0, 1⟩), (.commaToken, ⟨1, 2⟩), (.identifier, ⟨2, 3⟩),
     (.commaToken, ⟨3, 4⟩), (.identifier, ⟨4, 5⟩)] := by decide +kernel

example : walk "a?b:c?d:e" =
    [(.conditionalExpression, ⟨0, 9⟩), (.identifier, ⟨0, 1⟩), (.questionToken, ⟨1, 2⟩),
     (.identifier, ⟨2, 3⟩), (.colonToken, ⟨3, 4⟩), (.conditionalExpression, ⟨4, 9⟩),
     (.identifier, ⟨4, 5⟩), (.questionToken, ⟨5, 6⟩), (.identifier, ⟨6, 7⟩),
     (.colonToken, ⟨7, 8⟩), (.identifier, ⟨8, 9⟩)] := by decide +kernel

example : (match parse "a,b?c:d" with
    | .hit n 7 tr => n.kind == .binaryExpression &&
        tr.marks.contains ⟨.expression, "comma", 1, 7⟩ &&
        tr.marks.contains ⟨.conditional_expression, "ternary", 3, 7⟩
    | _ => false) = true := by decide +kernel

example : walk "a=b+=c" =
    [(.binaryExpression, ⟨0, 6⟩), (.identifier, ⟨0, 1⟩), (.equalsToken, ⟨1, 2⟩),
     (.binaryExpression, ⟨2, 6⟩), (.identifier, ⟨2, 3⟩), (.plusEqualsToken, ⟨3, 5⟩),
     (.identifier, ⟨5, 6⟩)] := by decide +kernel

example : walk "a=b,c=d" =
    [(.binaryExpression, ⟨0, 7⟩), (.binaryExpression, ⟨0, 3⟩),
     (.identifier, ⟨0, 1⟩), (.equalsToken, ⟨1, 2⟩), (.identifier, ⟨2, 3⟩),
     (.commaToken, ⟨3, 4⟩), (.binaryExpression, ⟨4, 7⟩),
     (.identifier, ⟨4, 5⟩), (.equalsToken, ⟨5, 6⟩), (.identifier, ⟨6, 7⟩)] := by decide +kernel

example : walk "a=b?c=d:e" =
    [(.binaryExpression, ⟨0, 9⟩), (.identifier, ⟨0, 1⟩), (.equalsToken, ⟨1, 2⟩),
     (.conditionalExpression, ⟨2, 9⟩), (.identifier, ⟨2, 3⟩), (.questionToken, ⟨3, 4⟩),
     (.binaryExpression, ⟨4, 7⟩), (.identifier, ⟨4, 5⟩), (.equalsToken, ⟨5, 6⟩),
     (.identifier, ⟨6, 7⟩), (.colonToken, ⟨7, 8⟩), (.identifier, ⟨8, 9⟩)] := by decide +kernel

example : walk "1=x" =
    [(.binaryExpression, ⟨0, 3⟩), (.numericLiteral, ⟨0, 1⟩),
     (.equalsToken, ⟨1, 2⟩), (.identifier, ⟨2, 3⟩)] := by decide +kernel

example : (match parse "(x)\n += y" (.root .tsx) with
    | .hit n 9 tr => n.kind == .binaryExpression &&
        tr.marks.contains ⟨.assignment_expression, "assign", 3, 9⟩ &&
        tr.marks.contains ⟨.assignment_operator, "plus", 3, 7⟩
    | _ => false) = true := by decide +kernel

example : (match parse "a+b=c" with
    | .hit n 3 _ => n.kind == .binaryExpression
    | _ => false) = true := by decide +kernel

private def restricted (text : String) : Option (Nat × List Bool) :=
  match parse text ⟨.tsx, { allowIn := false, decorator := true }⟩ with
  | .fail _ => none
  | .hit n stop _ =>
    if n.preorder.any (fun x => x.flags.decorator) then none
    else some (stop, n.preorder.map (fun x => x.flags.disallowIn))

example : restricted "a in b" = some (1, [true]) := by decide +kernel
example : restricted "(a in b) in c" = some (8, [true, false, false, false, false]) := by decide +kernel
example : restricted "a?b in c:d in e" =
    some (10, [true, true, true, false, false, false, false, true, true]) := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "(x" 2 := by decide +kernel
example : errorAt "a," 2 := by decide +kernel
example : errorAt "a?" 2 := by decide +kernel
example : errorAt "a?b" 3 := by decide +kernel
example : errorAt "a?b:" 4 := by decide +kernel
example : errorAt "a=" 2 := by decide +kernel

end Spec.TypeScript.Full.ExpressionExamples
