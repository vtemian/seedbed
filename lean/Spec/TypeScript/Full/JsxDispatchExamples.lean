import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JsxDispatchExamples

private def parse (text : String) (mode := Mode.tsx) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 128 .assignment_expression (.root mode) 0

private def commits (text : String) (kind : Kind) (r : Rule) (label : String) (mode := Mode.tsx) : Bool :=
  match parse text mode with
  | .hit n stop tr => stop == text.length && n.kind == kind &&
    tr.marks.any (fun m => m.rule == r && m.label == label)
  | _ => false

example : commits "<T>x" .typeAssertionExpression .type_assertion "angle" .ts := by decide +kernel
example : commits "<T>x</T>" .jsxElement .update_expression "jsx" := by decide +kernel
example : commits "!<A/>" .prefixUnaryExpression .unary_expression "jsx" := by decide +kernel
example : commits "!(<A/>)" .prefixUnaryExpression .update_expression "jsx" := by decide +kernel
example : commits "<T,>(x:T)=><C<T>/>" .arrowFunction .update_expression "jsx" := by decide +kernel
example : commits "<></> ** x" .binaryExpression .jsx_fragment "fragment" := by decide +kernel

example : (match parse " <A/><B/>" with
    | .fail (.syntaxError 1) => true
    | _ => false) = true := by decide +kernel

example : commits "<A>=</A>" .jsxElement .jsx_child "text" := by decide +kernel
example : commits "<><B/>=</>" .jsxFragment .jsx_child "text" := by decide +kernel
example : commits "<A/>===x" .binaryExpression .jsx_element "tag" := by decide +kernel
example : commits "<>=</>===x" .binaryExpression .jsx_fragment "fragment" := by decide +kernel

end Spec.TypeScript.Full.JsxDispatchExamples
