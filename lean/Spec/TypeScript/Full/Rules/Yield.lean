import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (tok)

def binaryLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwIn => ctx.flags.allowIn
  | .kwAs | .kwSatisfies => true
  | k => (BinaryOp.all.takeWhile (· != .comma)).any (fun op => op.token == k)

def expressionLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwThis | .kwSuper | .kwNull | .kwTrue | .kwFalse | .numericLiteral | .bigIntLiteral
  | .stringLiteral | .templateHead | .noSubstitutionTemplateLiteral | .backtick
  | .leftParen | .leftBracket | .leftBrace | .kwFunction | .kwClass | .kwNew | .slashAssign
  | .tilde | .bang | .kwDelete | .kwTypeof | .kwVoid | .increment | .decrement
  | .privateIdentifier | .at | .rightShiftAssign | .unsignedRightShiftAssign => true
  | k => Initial.NameRole.ordinary.accepts k || binaryLead ctx k

def expressionStart {r : Rule} : Body r Unit :=
  .choice (.map (fun _ => ()) (.guard (fun ctx t => expressionLead ctx t.kind) (.peek .normal)))
    (.look (.seq (tok .kwImport) (.guard (fun _ t =>
      t.kind == .leftParen || t.kind == .less || t.kind == .dot) (.peek .normal))))

def yieldHead : Body .yield_expression (Token × Token) :=
  .guard (fun ctx pair => ctx.flags.yieldContext || sameLineOperand pair.2)
    (.seq (tok .kwYield) (.peek .normal))

def yieldInline : Body .yield_expression (Token × Token) :=
  .guard (fun _ pair => !pair.2.precedingLineBreak) yieldHead

def yieldBare : Body .yield_expression Node :=
  .tag ⟨"bare", by decide⟩ (.mapWithContext (fun ctx pair =>
    Node.inContext ctx pair.1.span .yieldExpression (.optional none (.optional none .nil))) yieldHead)

def yieldDelegate : Body .yield_expression Node :=
  .tag ⟨"delegate", by decide⟩ (.mapWithContext (fun ctx ((t, _), star, operand) =>
    let op := Node.inContext ctx star.span .asteriskToken .nil
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .yieldExpression
      (.optional (some op) (.optional (some operand) .nil)))
    (.seq yieldInline (.seq (tok .star) (.cut (.within .freshAssignment (.ref .assignment_expression))))))

def yieldValue : Body .yield_expression Node :=
  .tag ⟨"value", by decide⟩ (.mapWithContext (fun ctx ((t, _), _, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .yieldExpression
      (.optional none (.optional (some operand) .nil)))
    (.seq yieldInline (.seq expressionStart (.cut (.within .freshAssignment (.ref .assignment_expression))))))

def yieldExpression : Body .yield_expression Node :=
  .choice yieldDelegate (.choice yieldValue yieldBare)

end Spec.TypeScript.Full
