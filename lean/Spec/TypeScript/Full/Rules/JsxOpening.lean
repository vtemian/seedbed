import Spec.TypeScript.Full.Rules.JsxEntry
import Spec.TypeScript.Full.Rules.JsxName

namespace Spec.TypeScript.Full

open Initial (opt)

def jsxOpeningHead : Body .jsx_opening_element (Token × Node × Option Delimited × Node) :=
  let types : Body .jsx_opening_element Delimited :=
    .map Prod.snd (.seq (nextKind .less) (.ref .type_arguments))
  .tag ⟨"head", by decide⟩ (.seq (jsxStart .less)
    (.seq (.ref .jsx_tag_name) (.seq (opt types) (.ref .jsx_attributes))))

def jsxRight {r} : Body r Token :=
  .map Prod.snd (.seq (.validate (fun _ t => if t.kind == .greater then none else some t.span.start)
    (.peek .jsxTag)) (.tok .jsxTag .greater))

def jsxOpeningEnd : Body .jsx_opening_element (Bool × Token) :=
  .choice (.tag ⟨"open", by decide⟩ (.map (fun r => (false, r)) (.tok .jsxTag .greater)))
    (.tag ⟨"self_closing", by decide⟩ (.map (fun (_, r) => (true, r))
      (.seq (requiredRight .slash) jsxRight)))

def jsxOpeningElement : Body .jsx_opening_element Node :=
  .mapWithContext (fun ctx ((l, name, types, attrs), selfClosing, r) =>
    let span : Span := ⟨l.span.start, r.span.stop⟩
    let fields : Fields Node Kind.jsxOpeningElement.layout :=
      .child name (.optionalMany (types.map Delimited.items) (.child attrs .nil))
    if selfClosing then Node.inContext ctx span .jsxSelfClosingElement fields
    else Node.inContext ctx span .jsxOpeningElement fields)
    (.seq jsxOpeningHead (.cut jsxOpeningEnd))

def jsxSelfClosingElement : Body .jsx_self_closing_element Node :=
  .tag ⟨"tag", by decide⟩
    (.guard (fun _ n => n.kind == .jsxSelfClosingElement) (.ref .jsx_opening_element))

def jsxClosingElement : Body .jsx_closing_element Node :=
  .tag ⟨"tag", by decide⟩ (.mapWithContext (fun ctx (l, name, r) =>
    Node.inContext ctx ⟨l.span.start, r.span.stop⟩ .jsxClosingElement (.child name .nil))
    (.seq (.tok .jsxChild .lessSlash) (.cut (.seq (.ref .jsx_tag_name) jsxRight))))

def jsxOpeningFragment : Body .jsx_opening_fragment Node :=
  .tag ⟨"open", by decide⟩ (.mapWithContext (fun ctx (l, r) =>
    Node.inContext ctx ⟨l.span.start, r.span.stop⟩ .jsxOpeningFragment .nil)
    (.seq (jsxStart .less) (.tok .jsxTag .greater)))

def jsxClosingFragment : Body .jsx_closing_fragment Node :=
  .tag ⟨"close", by decide⟩ (.mapWithContext (fun ctx (l, r) =>
    Node.inContext ctx ⟨l.span.start, r.span.stop⟩ .jsxClosingFragment .nil)
    (.seq (.tok .jsxChild .lessSlash) jsxRight))

end Spec.TypeScript.Full
