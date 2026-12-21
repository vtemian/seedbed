import Spec.TypeScript.Full.Rules.Atoms

namespace Spec.TypeScript.Full

open Initial (opt tok)

def leftHandSide : Body .left_hand_side Node :=
  .choice (.tag ⟨"super", by decide⟩ (.ref .super_expression))
    (.tag ⟨"primary", by decide⟩ (.ref .primary_expression))

def prefixUnary {r : Rule} (label : Alternative r) (kind : TokenKind)
    (h : kind ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (arg : Body r Node) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .prefixUnaryExpression
      (.token kind h (.child operand .nil))) (.seq (tok kind) (.cut arg)))

def postfixToken (kind : TokenKind) : Body .update_expression Token :=
  .guard (fun _ t => !t.precedingLineBreak) (tok kind)

def postfixUpdate (label : Alternative .update_expression) (kind : TokenKind)
    (h : kind ∈ [TokenKind.increment, .decrement]) : Body .update_expression (Node → Node) :=
  .tag label (.mapWithContext (fun ctx t operand =>
    Node.inContext ctx ⟨operand.span.start, t.span.stop⟩ .postfixUnaryExpression
      (.token kind h (.child operand .nil))) (postfixToken kind))

def updateTail : Body .update_expression (Node → Node) :=
  .choice (postfixUpdate ⟨"post_increment", by decide⟩ .increment (by decide))
    (postfixUpdate ⟨"post_decrement", by decide⟩ .decrement (by decide))

def updateOperand : Body .update_expression Node :=
  .map (fun (head, tail) =>
    match tail with
    | none => head
    | some build => build head)
    (.seq (.tag ⟨"operand", by decide⟩ (.ref .left_hand_side)) (opt updateTail))

def updateExpression : Body .update_expression Node :=
  .choice (prefixUnary ⟨"pre_increment", by decide⟩ .increment (by decide) (.ref .left_hand_side))
    (.choice (prefixUnary ⟨"pre_decrement", by decide⟩ .decrement (by decide) (.ref .left_hand_side))
      updateOperand)

end Spec.TypeScript.Full
