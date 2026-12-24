import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (Items tok)

def decoratorExpression : Body .decorator_expression Node :=
  .tag ⟨"operand", by decide⟩ (.within .decorator (.ref .left_hand_side))

def decorator : Body .decorator Node :=
  .tag ⟨"at", by decide⟩ (.mapWithContext (fun ctx (t, expr, stop) =>
    Node.inContext ctx ⟨t.span.start, stop⟩ .decorator (.child expr .nil))
    (.seq (tok .at) (.seq (.cut (.choice (.ref .decorator_expression) missingExpression)) .here)))

def decoratorList : Body .decorator_list (Items Node) :=
  .tag ⟨"decorators", by decide⟩ (.map (fun (start, first, rest, stop) =>
    ⟨⟨start, stop⟩, first :: rest, false⟩)
    (.seq .here (.seq (.ref .decorator) (.seq (.many (.ref .decorator)) .here))))

end Spec.TypeScript.Full
