import Spec.TypeScript.Full.Rules.JsxEntry
import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (opt tok)

def jsxAttribute : Body .jsx_attribute Node :=
  let name : Body .jsx_attribute Node := .tag ⟨"name", by decide⟩ (.ref .jsx_attribute_name)
  let value : Body .jsx_attribute Node := .tag ⟨"value", by decide⟩ (.map Prod.snd
    (.seq (tok .equal) (.cut (.within (.jsx .attribute)
      (.choice (.ref .jsx_attribute_value) missingExpression)))))
  .mapWithContext (fun ctx (key, init) =>
    Node.inContext ctx ⟨key.span.start, (init.getD key).span.stop⟩ .jsxAttribute
      (.child key (.optional init .nil)))
    (.seq name (opt value))

def jsxAttributes : Body .jsx_attributes Node :=
  let item : Body .jsx_attributes Node := .choice (.ref .jsx_spread_attribute) (.ref .jsx_attribute)
  .tag ⟨"list", by decide⟩ (.mapWithContext (fun ctx (p, items, q) =>
    let start := (items.head?.map (·.span.start)).getD p
    Node.inContext ctx ⟨start, q⟩ .jsxAttributes (.many ⟨⟨p, q⟩, items, false⟩ .nil))
    (.seq .here (.seq (.many item) .here)))

def jsxAttributeValue : Body .jsx_attribute_value Node :=
  .choice ((stringLeaf (r := .jsx_attribute_value) ⟨"string", by decide⟩).form .jsxAttribute)
    (.choice (.tag ⟨"expression", by decide⟩ (.ref .jsx_expression))
      (.choice (.tag ⟨"fragment", by decide⟩ (.ref .jsx_fragment))
        (.tag ⟨"element", by decide⟩ (.ref .jsx_element))))

def jsxSpreadOperand {r} : Body r Node :=
  .within (.jsx .expression) (.choice (.ref .expression) missingExpression)

def jsxSpreadAttribute : Body .jsx_spread_attribute Node :=
  .tag ⟨"spread", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .jsxSpreadAttribute (.child e.value.2 .nil))
    (.delimited (tok .leftBrace) (.seq (requiredRight .ellipsis) jsxSpreadOperand)
      (requiredRight .rightBrace)))

def jsxExpression : Body .jsx_expression Node :=
  let spread : Body .jsx_expression Token := .map Prod.snd
    (.seq (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == .jsxChild) .context) (tok .ellipsis))
  let left : Body .jsx_expression Token :=
    .map Prod.fst (.seq (jsxStart .leftBrace) (.negative spread))
  .tag ⟨"container", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .jsxExpression (.optional none (.optional e.value .nil)))
    (.delimited left (opt (.within (.jsx .expression) (.ref .expression))) (requiredRight .rightBrace)))

def jsxSpreadChild : Body .jsx_spread_child Node :=
  let left : Body .jsx_spread_child Token :=
    .map Prod.fst (.seq (.tok .jsxChild .leftBrace) (.look (tok .ellipsis)))
  .tag ⟨"spread", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .jsxExpression
      (.optional (some e.value.1) (.optional (some e.value.2) .nil)))
    (.delimited left (.seq (tokenNode .ellipsis .dotDotDotToken .nil) jsxSpreadOperand)
      (requiredRight .rightBrace)))

end Spec.TypeScript.Full
