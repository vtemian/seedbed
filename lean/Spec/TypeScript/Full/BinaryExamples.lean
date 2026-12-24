import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.BinaryExamples

private def parse (text : String) (allowIn : Bool := true) : Initial.Reply Node :=
  let src := Initial.ascii text
  Initial.run grammar src (ranks.fuel src) .logical_or ⟨.ts, { allowIn }⟩ 0

private def operatorSpan : Node → Option (Kind × Span)
  | .mk span .binaryExpression (.child _ (.child op (.child _ .nil))) _ => some (op.kind, span)
  | _ => none

private def groups (text : String) (expected : List (Kind × Span)) : Bool :=
  match parse text with
  | .hit n stop _ => stop == text.length && n.preorder.filterMap operatorSpan == expected
  | .fail _ => false

example : groups "a-b-c" [(.minusToken, ⟨0, 5⟩), (.minusToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "a**b**c" [(.asteriskAsteriskToken, ⟨0, 7⟩), (.asteriskAsteriskToken, ⟨3, 7⟩)] := by
  decide +kernel
example : groups "a+b*c" [(.plusToken, ⟨0, 5⟩), (.asteriskToken, ⟨2, 5⟩)] := by decide +kernel
example : groups "a*b+c" [(.plusToken, ⟨0, 5⟩), (.asteriskToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "a/b%c" [(.percentToken, ⟨0, 5⟩), (.slashToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "a<<b>>c>>>d" [(.greaterThanGreaterThanGreaterThanToken, ⟨0, 11⟩),
    (.greaterThanGreaterThanToken, ⟨0, 7⟩), (.lessThanLessThanToken, ⟨0, 4⟩)] := by decide +kernel
example : groups "a<b>=c" [(.greaterThanEqualsToken, ⟨0, 6⟩), (.lessThanToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "a>b<=c" [(.lessThanEqualsToken, ⟨0, 6⟩), (.greaterThanToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "#x in y instanceof Z" [(.instanceOfKeyword, ⟨0, 20⟩), (.inKeyword, ⟨0, 7⟩)] := by
  decide +kernel
example : groups "a==b!=c" [(.exclamationEqualsToken, ⟨0, 7⟩), (.equalsEqualsToken, ⟨0, 4⟩)] := by
  decide +kernel
example : groups "a===b!==c" [(.exclamationEqualsEqualsToken, ⟨0, 9⟩),
    (.equalsEqualsEqualsToken, ⟨0, 5⟩)] := by decide +kernel
example : groups "a&b^c|d" [(.barToken, ⟨0, 7⟩), (.caretToken, ⟨0, 5⟩),
    (.ampersandToken, ⟨0, 3⟩)] := by decide +kernel
example : groups "a??b||c&&d" [(.barBarToken, ⟨0, 10⟩), (.questionQuestionToken, ⟨0, 4⟩),
    (.ampersandAmpersandToken, ⟨6, 10⟩)] := by decide +kernel
example : groups "a||b??c" [(.questionQuestionToken, ⟨0, 7⟩), (.barBarToken, ⟨0, 4⟩)] := by decide +kernel

example : (match parse "a+b as T satisfies U" with
    | .hit n 20 tr =>
      (n.preorder.map Node.kind).take 3 == [.satisfiesExpression, .asExpression, .binaryExpression] &&
      tr.marks.contains ⟨.relational, "as", 3, 8⟩ && tr.marks.contains ⟨.relational, "satisfies", 8, 20⟩
    | _ => false) = true := by decide +kernel

example : groups "x as T ** y ** z" [(.asteriskAsteriskToken, ⟨0, 16⟩),
    (.asteriskAsteriskToken, ⟨10, 16⟩)] := by decide +kernel
example : groups "x as T + y * z" [(.plusToken, ⟨0, 14⟩), (.asteriskToken, ⟨9, 14⟩)] := by decide +kernel

example : (match parse "x as T in xs" false with
    | .hit n 6 tr => n.kind == .asExpression && n.preorder.all (·.flags.disallowIn) &&
      tr.tokens.map Token.kind == [.identifier, .kwAs, .identifier]
    | _ => false) = true := by decide +kernel

example : (match parse "x\nas T" with
    | .hit n 1 tr => n.kind == .identifier && tr.tokens.map Token.kind == [.identifier]
    | _ => false) = true := by decide +kernel

example : (match parse "#x in y" false with
    | .hit n 2 ⟨[t], _⟩ => n.flags.disallowIn && t.kind == .privateIdentifier
    | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "a+" 2 := by decide +kernel
example : errorAt "a**" 3 := by decide +kernel
example : errorAt "x as T + ;" 9 := by decide +kernel
example : errorAt "x s\\u0061tisfies T" 2 := by decide +kernel
example : errorAt "x \\u0069n y" 2 := by decide +kernel
example : errorAt "x inst\\u{61}nceof y" 2 := by decide +kernel
example : (match parse "x \\u0069n y" false with
    | .hit n 1 ⟨[t], _⟩ => n.flags.disallowIn && t.kind == .identifier
    | _ => false) = true := by decide +kernel
example : errorAt "super" 5 := by decide +kernel
example : (match parse "super.x" with
    | .hit n 7 ⟨tokens, marks⟩ =>
        n.preorder.map Node.kind == [.propertyAccessExpression, .superKeyword, .identifier] &&
        tokens.map Token.kind == [.kwSuper, .dot, .identifier] &&
        marks.contains ⟨.left_hand_side, "super", 0, 5⟩ &&
        marks.contains ⟨.left_hand_side, "property", 5, 7⟩ &&
        marks.contains ⟨.property_access, "name", 6, 7⟩
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.BinaryExamples
