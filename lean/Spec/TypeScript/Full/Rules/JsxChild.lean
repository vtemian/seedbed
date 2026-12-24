import Spec.TypeScript.Full.Rules.JsxEntry

namespace Spec.TypeScript.Full

def jsxTextChild (label : Alternative .jsx_child) (kind : TokenKind) :
    Body .jsx_child Node :=
  .tag label (.mapWithContext (fun ctx t =>
    Node.inContext ctx t.span .jsxText (.derived (.flag (kind == .jsxTextAllWhiteSpaces) .nil)))
    (jsxStartAt .jsxChild kind))

def jsxChild : Body .jsx_child Node :=
  .choice (jsxTextChild ⟨"text", by decide⟩ .jsxText)
    (.choice (jsxTextChild ⟨"whitespace", by decide⟩ .jsxTextAllWhiteSpaces)
      (.choice (.tag ⟨"spread", by decide⟩ (.ref .jsx_spread_child))
        (.choice (.tag ⟨"expression", by decide⟩ (.ref .jsx_expression))
          (.choice (.tag ⟨"fragment", by decide⟩ (.ref .jsx_fragment))
            (.tag ⟨"element", by decide⟩ (.ref .jsx_element))))))

def jsxChildren : Body .jsx_children (Initial.Items Node) :=
  .tag ⟨"list", by decide⟩ (.map (fun (start, children, stop) =>
    ⟨⟨start, stop⟩, children, false⟩)
    (.seq .here (.seq (.many (.ref .jsx_child)) .here)))

end Spec.TypeScript.Full
