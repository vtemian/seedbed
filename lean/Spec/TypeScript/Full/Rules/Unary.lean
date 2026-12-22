import Spec.TypeScript.Full.Rules.TypeArguments
import Spec.TypeScript.Full.Rules.Update

namespace Spec.TypeScript.Full

open Initial (opt tok)

def sameLineOperand (t : Token) : Bool :=
  !t.precedingLineBreak && (Initial.NameRole.property.accepts t.kind ||
    t.kind == .privateIdentifier || t.kind == .numericLiteral ||
    t.kind == .bigIntLiteral || t.kind == .stringLiteral)

def awaitHead : Body .await_expression Token :=
  .map Prod.fst (.guard (fun ctx pair => ctx.flags.awaitContext || sameLineOperand pair.2)
    (.seq (tok .kwAwait) (.peek .normal)))

def unaryOperand {r} : Body r Node := .within (.jsx .unary) (.ref .unary_expression)

def awaitExpression : Body .await_expression Node :=
  .tag ⟨"operand", by decide⟩ (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .awaitExpression (.child operand .nil))
    (.seq awaitHead (.cut unaryOperand)))

def missingExpression {r} : Body r Node :=
  .validate (fun _ n => some n.span.start)
    (.mapWithContext (fun ctx (pos, t) =>
      let start := if t.kind == .eof then pos else t.span.start
      Node.inContext ctx ⟨start, start⟩ .identifier (.derived .nil))
      (.seq .here (.peek .normal)))

def typeAssertion : Body .type_assertion Node :=
  .tag ⟨"angle", by decide⟩ (.mapWithContext (fun ctx (left, ty, _, operand) =>
    Node.inContext ctx ⟨left.span.start, operand.span.stop⟩ .typeAssertionExpression
      (.child ty (.child operand .nil)))
    (.seq (tok .less) (.cut (.seq (.ref .type)
      (.seq typeArgumentClose (.choice (.ref .unary_expression) missingExpression))))))

private def keywordUnary (label : Alternative .unary_expression) (keyword : TokenKind)
    (kind : Kind) (fields : Node → Fields Node kind.layout) : Body .unary_expression Node :=
  .tag label (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ kind (fields operand))
    (.seq (tok keyword) (.cut unaryOperand)))

def unaryJsx : Body .unary_expression Node :=
  let start : Body .unary_expression Token :=
    .guard (fun ctx t => ctx.flags.jsxEntry == .unary && t.kind == .less) (.peek .normal)
  .tag ⟨"jsx", by decide⟩ (.map Prod.snd (.seq start (.cut jsxRoot)))

def unaryPrefixes : List (Body .unary_expression Node) :=
  [prefixUnary ⟨"plus", by decide⟩ .plus (by decide) unaryOperand,
   prefixUnary ⟨"minus", by decide⟩ .minus (by decide) unaryOperand,
   prefixUnary ⟨"tilde", by decide⟩ .tilde (by decide) unaryOperand,
   prefixUnary ⟨"not", by decide⟩ .bang (by decide) unaryOperand,
   keywordUnary ⟨"delete", by decide⟩ .kwDelete .deleteExpression (fun n => .child n .nil),
   keywordUnary ⟨"typeof", by decide⟩ .kwTypeof .typeOfExpression (fun n => .child n .nil),
   keywordUnary ⟨"void", by decide⟩ .kwVoid .voidExpression (fun n => .child n .nil),
   .tag ⟨"await", by decide⟩ (.ref .await_expression),
   .tag ⟨"assertion", by decide⟩ (.ref .type_assertion), unaryJsx]

def unaryExpression : Body .unary_expression Node :=
  unaryPrefixes.foldr Initial.Form.choice
    (.tag ⟨"update", by decide⟩ (.within (.jsx .expression) (.ref .update_expression)))

def allowsPower (mode : Mode) : TokenKind → Bool
  | .plus | .minus | .tilde | .bang | .kwDelete | .kwTypeof | .kwVoid | .kwAwait => false
  | .less => mode == .tsx
  | _ => true

def powerIssue (ctx : Initial.Context) (parts : Token × Node × Token) : Option Nat :=
  if parts.2.2.kind == .power && !allowsPower ctx.mode parts.1.kind then some parts.1.span.start
  else none

def powerBase : Body .exponentiation_expression Node :=
  .tag ⟨"unary", by decide⟩ (.map (fun parts => parts.2.1)
    (.validate powerIssue (.seq (.peek .normal) (.seq (.ref .unary_expression) (.peek .normal)))))

def exponentiationExpression : Body .exponentiation_expression Node :=
  .mapWithContext (fun ctx (left, rest) =>
    match rest with
    | none => left
    | some (t, right) => Node.binary ctx left .power t.span right)
    (.seq powerBase
      (opt (.tag ⟨"power", by decide⟩
        (.seq (tok .power) (.cut (.ref .exponentiation_expression))))))

end Spec.TypeScript.Full
