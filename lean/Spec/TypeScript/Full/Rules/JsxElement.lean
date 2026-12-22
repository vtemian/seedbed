import Spec.TypeScript.EvalSource
import Spec.TypeScript.Full.Body
import Spec.TypeScript.Full.JsxMatch

namespace Spec.TypeScript.Full

open Initial (Context Items opt)

def Node.jsxName : Node → Node
  | .mk _ .jsxOpeningElement (.child name _) _ => name
  | .mk _ .jsxSelfClosingElement (.child name _) _ => name
  | .mk _ .jsxClosingElement (.child name _) _ => name
  | n => n

def Node.jsxKey (src : Source) (name : Node) : List (String × Source) :=
  (name.jsxSegments src).map fun (kind, bytes) => (kind.name, bytes)

def jsxChildScope : Source × Node → Initial.Scope
  | (src, head) =>
    if head.kind == .jsxSelfClosingElement then .jsx .expression
    else .jsx (.child (head.jsxName.jsxKey src))

abbrev JsxTail := Option (Items Node × Option Node)

def jsxElementTail : Body .jsx_element JsxTail :=
  let self : Body .jsx_element Initial.Context :=
    .guard (fun ctx _ => ctx.flags.jsxEntry.goal == .normal) .context
  .choice (.map (fun _ => none) self)
    (.map some (.seq (.ref .jsx_children) (opt (.ref .jsx_closing_element))))

def jsxPairIssue (src : Source) (ctx : Context) (head : Node) (ending : JsxTail) : Option Nat :=
  match ending with
  | none => none
  | some (_, none) => some head.jsxName.span.start
  | some (_, some closing) =>
    if jsxNamesMatch src head.jsxName closing.jsxName then none
    else match ctx.flags.jsxEntry with
      | .child parent =>
        if parent == closing.jsxName.jsxKey src then some (head.span.start + 1)
        else some (closing.span.start + 2)
      | _ => some (closing.span.start + 2)

def Node.jsxPair (ctx : Context) (head : Node) (ending : JsxTail) : Node :=
  match ending with
  | some (children, some closing) =>
    .inContext ctx ⟨head.span.start, closing.span.stop⟩ .jsxElement
      (.child head (.many children (.child closing .nil)))
  | _ => head

def jsxElement : Body .jsx_element Node :=
  .tag ⟨"tag", by decide⟩ (.mapWithContext (fun ctx ((_, head), ending) =>
    Node.jsxPair ctx head ending)
    (.validate (fun ctx ((src, head), ending) => jsxPairIssue src ctx head ending)
      (.scopedSeq jsxChildScope (.seq .source (.ref .jsx_opening_element)) jsxElementTail)))

def jsxFragment : Body .jsx_fragment Node :=
  let children : Body .jsx_fragment (Items Node) := .within (.jsx (.child [])) (.ref .jsx_children)
  .tag ⟨"fragment", by decide⟩ (.mapWithContext (fun ctx (_, head, items, ending) =>
    let closing := ending.getD head
    Node.inContext ctx ⟨head.span.start, closing.span.stop⟩ .jsxFragment
      (.child head (.many items (.child closing .nil))))
    (.validate (fun _ (start, _, _, closing) => if closing.isNone then some start else none)
      (.seq .here (.seq (.ref .jsx_opening_fragment) (.seq children (opt (.ref .jsx_closing_fragment)))))))

end Spec.TypeScript.Full
