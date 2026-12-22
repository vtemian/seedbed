import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial (Context tok)

def Node.jsxIdentifier (ctx : Context) (t : Token) : Node :=
  .inContext ctx t.span .identifier (.derived .nil)

def Node.jsxBase (ctx : Context) (t : Token) : Node :=
  if t.kind == .kwThis then .inContext ctx t.span .thisKeyword .nil
  else .jsxIdentifier ctx t

def jsxIdentifier {r} : Body r Token := .name .jsxTag .property

def jsxNamespacedName : Body .jsx_namespaced_name Node :=
  let check : Body .jsx_namespaced_name Token :=
    .validate (fun _ t => if Initial.NameRole.property.accepts t.kind then none else some t.span.start)
      (.peek .jsxTag)
  .tag ⟨"colon", by decide⟩ (.mapWithContext (fun ctx (ns, _, _, name) =>
    Node.inContext ctx ⟨ns.span.start, name.span.stop⟩ .jsxNamespacedName
      (.child (.jsxIdentifier ctx ns) (.child (.jsxIdentifier ctx name) .nil)))
    (.seq jsxIdentifier (.seq (tok .colon) (.cut (.seq check jsxIdentifier)))))

def jsxMemberPart : Body .jsx_member_name Node :=
  let check : Body .jsx_member_name Token := .validate (fun _ t =>
    if t.flags.fixed || t.flags.braced || !propertyWord t then some t.span.start else none) (.peek .normal)
  let right : Body .jsx_member_name Node :=
    .validate (fun _ n => if n.kind == .privateIdentifier then some n.span.stop else none)
      (.ref .property_access)
  .map (fun (_, _, n) => n) (.seq (tok .dot) (.cut (.seq check right)))

def Node.jsxMember (ctx : Context) (head name : Node) : Node :=
  .inContext ctx ⟨head.span.start, name.span.stop⟩ .propertyAccessExpression
    (.child head (.optional none (.child name .nil)))

def jsxMemberName : Body .jsx_member_name Node :=
  .tag ⟨"dot", by decide⟩ (.mapWithContext (fun ctx (base, first, rest) =>
    (first :: rest).foldl (Node.jsxMember ctx) (Node.jsxBase ctx base))
    (.seq jsxIdentifier (.seq jsxMemberPart (.many jsxMemberPart))))

def jsxTagName : Body .jsx_tag_name Node :=
  let thisName : Body .jsx_tag_name Token := .guard (fun _ t => t.kind == .kwThis) jsxIdentifier
  .choice (.tag ⟨"namespace", by decide⟩ (.ref .jsx_namespaced_name))
    (.choice (.tag ⟨"member", by decide⟩ (.ref .jsx_member_name))
      (.choice (.tag ⟨"this", by decide⟩ (.mapWithContext Node.jsxBase thisName))
        (nameLeaf ⟨"identifier", by decide⟩ jsxIdentifier)))

def jsxAttributeName : Body .jsx_attribute_name Node :=
  .choice (.tag ⟨"namespace", by decide⟩ (.ref .jsx_namespaced_name))
    (nameLeaf ⟨"identifier", by decide⟩ jsxIdentifier)

end Spec.TypeScript.Full
