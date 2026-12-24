import Spec.TypeScript.Rules.Types

namespace Spec.TypeScript.Initial

def propertyName {r} (goal : Goal) (tag : Bool := false) : Body r Node :=
  .map (fun t => ⟨t.span, if tag ∧ t.kind = .kwThis then .thisKeyword else .identifier⟩)
    (.name goal .property)

private def jsxAttribute : Body .jsx_attribute Node :=
  .tag ⟨"expression", by decide⟩
    (.map (fun (name, _, l, e, r) =>
      let value := Node.mk ⟨l.span.start, r.span.stop⟩ (.jsxExpression e)
      .mk ⟨name.span.start, r.span.stop⟩ (.jsxAttribute name value))
      (propertyName .jsxTag ⋄ .tok .jsxTag .equal ⋄ .tok .jsxTag .leftBrace ⋄
       .ref .expression ⋄ tok .rightBrace))

private def jsxElement : Body .jsx_self_closing_element Node :=
  .tag ⟨"tag", by decide⟩
    (.map (fun (l, name, types, p, attrs, q, _, r) =>
      let start := (attrs.head?.map fun a => a.span.start).getD p
      let props := Node.mk ⟨start, q⟩ (.jsxAttributes ⟨⟨p, q⟩, attrs, false⟩)
      .mk ⟨l.span.start, r.span.stop⟩ (.jsxSelfClosingElement name (types.map Delimited.items) props))
      (.tok .jsxTag .less ⋄ propertyName .jsxTag true ⋄ opt (.ref .type_arguments) ⋄ .here ⋄
       .many (.ref .jsx_attribute) ⋄ .here ⋄ .tok .jsxTag .slash ⋄ .tok .jsxTag .greater))

def primaryAtom : Body .primary_expression Node :=
  .choice (.tag ⟨"name", by decide⟩ ident)
  (.choice (.tag ⟨"integer", by decide⟩
    (.map (fun t => .mk t.span .numericLiteral) (tok .numericLiteral)))
  (.choice (.tag ⟨"bigint", by decide⟩
    (.map (fun t => .mk t.span .bigIntLiteral) (tok .bigIntLiteral)))
  (.choice (.tag ⟨"string", by decide⟩
    (.map (fun t => .mk t.span .stringLiteral) (tok .stringLiteral)))
  (.tag ⟨"regex", by decide⟩
    (.map (fun t => .mk t.span .regularExpressionLiteral) (.tok .regex .regex))))))

private def primary : Body .primary_expression Node :=
  .choice primaryAtom
  (.choice (.tag ⟨"group", by decide⟩
    (.map (fun (l, e, r) => .mk ⟨l.span.start, r.span.stop⟩ (.parenthesizedExpression e))
      (tok .leftParen ⋄ .ref .expression ⋄ tok .rightParen)))
  (.tag ⟨"jsx", by decide⟩ (.ref .jsx_self_closing_element)))

private def property : Body .left_hand_side (Node → Node) :=
  .tag ⟨"property", by decide⟩
    (.map (fun (_, name) base =>
      .mk ⟨base.span.start, name.span.stop⟩ (.propertyAccessExpression base name))
      (tok .dot ⋄ propertyName .normal))

def callHead : Body .left_hand_side (Option Delimited × Token) :=
  .attempt (opt (.ref .type_arguments) ⋄ tok .leftParen)

private def call : Body .left_hand_side (Node → Node) :=
  .tag ⟨"call", by decide⟩
    (.map (fun ((types, l), value, q, r) base =>
      let args := Items.mk ⟨l.span.stop, q⟩ value.toList false
      .mk ⟨base.span.start, r.span.stop⟩ (.callExpression base (types.map Delimited.items) args))
      (callHead ⋄ opt (.ref .expression) ⋄ .here ⋄ .cut (tok .rightParen)))

private def postfixAllowed (base : Node) (rest : List (Node → Node)) : Bool :=
  match base.kind with
  | .jsxSelfClosingElement .. => rest.isEmpty
  | _ => true

private def lhs : Body .left_hand_side Node :=
  .map (fun (base, rest) => rest.foldl (fun x f => f x) base)
    (.guard (fun _ (base, rest) => postfixAllowed base rest)
      (.tag ⟨"primary", by decide⟩ (.ref .primary_expression) ⋄ .many (.choice property call)))

private def chain {r} (first next : Alternative r) (operand : Body r Node)
    (kind : TokenKind) (op : Shape Node) : Body r Node :=
  .map (fun (base, rest) => rest.foldl (fun left (t, right) =>
    .mk ⟨left.span.start, right.span.stop⟩ (.binaryExpression left (.mk t.span op) right)) base)
    (.tag first operand ⋄ .many (.tag next (tok kind ⋄ .cut operand)))

def arrowTypes : Body .arrow_function Delimited :=
  .guard (fun ctx xs => decide (ctx.mode = .ts) || xs.items.trailingComma) (.ref .type_parameters)

def arrowHead : Body .arrow_function (Delimited × Delimited × Token) :=
  .attempt (arrowTypes ⋄ .ref .parameter_list ⋄ tok .arrow)

private def arrow : Body .arrow_function Node :=
  .tag ⟨"generic", by decide⟩
    (.map (fun ((ts, params, t), body) =>
      .mk ⟨ts.span.start, body.span.stop⟩
        (.arrowFunction ts.items params.items (.mk t.span .equalsGreaterThanToken) body))
      (arrowHead ⋄ .cut (.ref .concise_body)))

def expressionGrammar : Grammar Value
  | .expression => some (.tag ⟨"assignment", by decide⟩ (.ref .assignment_expression))
  | .assignment_expression => some (.choice (.tag ⟨"arrow", by decide⟩ (.ref .arrow_function))
      (.tag ⟨"conditional", by decide⟩ (.ref .conditional_expression)))
  | .arrow_function => some arrow
  | .concise_body => some (.tag ⟨"expression", by decide⟩ (.ref .assignment_expression))
  | .conditional_expression => some (.tag ⟨"binary", by decide⟩ (.ref .shift))
  | .shift => some (chain ⟨"operand", by decide⟩ ⟨"right", by decide⟩
      (.ref .multiplicative) .rightShift .greaterThanGreaterThanToken)
  | .multiplicative => some (chain ⟨"operand", by decide⟩ ⟨"divide", by decide⟩
      (.ref .left_hand_side) .slash .slashToken)
  | .left_hand_side => some lhs
  | .primary_expression => some primary
  | .jsx_self_closing_element => some jsxElement
  | .jsx_attribute => some jsxAttribute
  | r => typeGrammar r

end Spec.TypeScript.Initial
