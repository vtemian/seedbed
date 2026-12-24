import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial (opt tok)

def prefixUnary {r : Rule} (label : Alternative r) (kind : TokenKind)
    (h : kind ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (arg : Body r Node) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .prefixUnaryExpression
      (.token kind h (.child operand .nil))) (.seq (tok kind) (.cut arg)))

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

def jsxRoot {r} : Body r Node :=
  .within (.jsx .expression) (.choice (.ref .jsx_fragment) (.ref .jsx_element))

def jsxAhead : Body .update_expression Unit :=
  .look (.seq (tok .less) (.choice (.name .normal .property) (.tok .jsxTag .greater)))

def jsxUpdate : Body .update_expression Node :=
  .tag ⟨"jsx", by decide⟩ (.map (fun (_, root, _) => root)
    (.validate (fun _ (_, root, next) => if next.kind == .less then some root.span.start else none)
      (.seq jsxAhead (.seq (.cut jsxRoot) (.peek .normal)))))

def updateExpression : Body .update_expression Node :=
  .choice (prefixUnary ⟨"pre_increment", by decide⟩ .increment (by decide) (.ref .left_hand_side))
    (.choice (prefixUnary ⟨"pre_decrement", by decide⟩ .decrement (by decide) (.ref .left_hand_side))
      (.choice jsxUpdate updateOperand))

end Spec.TypeScript.Full
