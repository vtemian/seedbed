import Spec.TypeScript.Full.Rules.Binary

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Kind.isLeftHandSide : Kind → Bool
  | .identifier | .privateIdentifier | .numericLiteral | .bigIntLiteral | .regularExpressionLiteral
  | .stringLiteral | .nullKeyword | .trueKeyword | .falseKeyword | .thisKeyword | .superKeyword
  | .importKeyword | .metaProperty | .parenthesizedExpression | .arrayLiteralExpression | .objectLiteralExpression
  | .propertyAccessExpression | .elementAccessExpression | .callExpression | .newExpression | .nonNullExpression
  | .expressionWithTypeArguments | .functionExpression | .classExpression
  | .noSubstitutionTemplateLiteral | .templateExpression | .taggedTemplateExpression
  | .jsxElement | .jsxSelfClosingElement | .jsxFragment => true
  | _ => false

private def simple : Infix .assignment_operator := ⟨⟨"equal", by decide⟩, .equal⟩

private def compound : List (Infix .assignment_operator) :=
  [⟨⟨"plus", by decide⟩, .plusAssign⟩,
   ⟨⟨"minus", by decide⟩, .minusAssign⟩,
   ⟨⟨"star", by decide⟩, .starAssign⟩,
   ⟨⟨"power", by decide⟩, .powerAssign⟩,
   ⟨⟨"slash", by decide⟩, .slashAssign⟩,
   ⟨⟨"percent", by decide⟩, .percentAssign⟩,
   ⟨⟨"left_shift", by decide⟩, .leftShiftAssign⟩,
   ⟨⟨"right_shift", by decide⟩, .rightShiftAssign⟩,
   ⟨⟨"unsigned_right_shift", by decide⟩, .unsignedRightShiftAssign⟩,
   ⟨⟨"ampersand", by decide⟩, .ampersandAssign⟩,
   ⟨⟨"bar", by decide⟩, .barAssign⟩,
   ⟨⟨"caret", by decide⟩, .caretAssign⟩,
   ⟨⟨"logical_and", by decide⟩, .logicalAndAssign⟩,
   ⟨⟨"logical_or", by decide⟩, .logicalOrAssign⟩,
   ⟨⟨"nullish", by decide⟩, .nullishAssign⟩]

def assignmentEntries := simple :: compound

def assignmentOps := assignmentEntries.map Infix.op

theorem assignmentOps_distinct : assignmentOps.length = 16 ∧
    (assignmentOps.map BinaryOp.token).Nodup := by decide +kernel

def assignmentToken (entry : Infix .assignment_operator) : Body .assignment_operator Node :=
  .tag entry.label (.mapWithContext (fun ctx t => entry.op.node ctx t.span) (tok entry.op.token))

def assignmentOperator : Body .assignment_operator Node :=
  compound.foldl (fun acc op => .choice acc (assignmentToken op)) (assignmentToken simple)

def conditionalExpression : Body .conditional_expression Node :=
  .mapWithContext (fun ctx (test, tail) =>
    match tail with
    | none => test
    | some (question, yes, colon, no) => Node.conditional ctx test question.span yes colon.span no)
    (.seq (.tag ⟨"binary", by decide⟩ (.ref .logical_or))
      (opt (.tag ⟨"ternary", by decide⟩
        (.seq (tok .question)
          (.seq (.cut (.within .conditionalTrue (.ref .assignment_expression)))
            (.seq (.cut (tok .colon)) (.cut (.ref .assignment_expression))))))))

def assignmentFallback : Body .assignment_expression Node :=
  .mapWithContext (fun ctx (head, rest) =>
    match rest with
    | none => head
    | some (op, right) => Node.binaryWithToken ctx head op right)
    (.suffix (fun _ n => n.kind.isLeftHandSide)
      (.tag ⟨"conditional", by decide⟩ (.ref .conditional_expression))
      (.tag ⟨"assign", by decide⟩
        (.seq (.ref .assignment_operator) (.cut (.ref .assignment_expression)))))

def assignmentExpression : Body .assignment_expression Node :=
  .choice (.tag ⟨"yield", by decide⟩ (.ref .yield_expression))
    (.choice (.tag ⟨"arrow", by decide⟩ (.ref .arrow_function)) assignmentFallback)

def expression : Body .expression Node :=
  .within .expression (binaryLevel ⟨"assignment", by decide⟩ (.ref .assignment_expression)
    ⟨⟨"comma", by decide⟩, .comma⟩)

end Spec.TypeScript.Full
