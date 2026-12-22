import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.TypeArguments

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.tupleOptional : Node → Option Node
  | .mk span .jSDocNullableType (.child inner (.flag true .nil)) flags =>
    some (.mk span .optionalType (.child inner .nil) flags)
  | _ => none

def optionalType : Body .optional_type Node :=
  .map (fun (n, _) => n.tupleOptional.getD n)
    (.suffix (fun _ n => n.tupleOptional.isSome) (.tag ⟨"type", by decide⟩ (.ref .type))
      (.tag ⟨"question", by decide⟩ (.peek .normal)))

def tupleOperand {r} (actual : Body r Node) : Body r Node :=
  let boundary : Body r Token := .guard (fun _ t =>
    t.kind == .rightBracket || t.kind == .comma) (.peek .normal)
  .choice (missingTypeAt boundary) actual

def restType : Body .rest_type Node :=
  .tag ⟨"dots", by decide⟩ (.mapWithContext (fun ctx (t, n) =>
    Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .restType (.child n .nil))
    (.seq (tok .ellipsis) (.cut (tupleOperand (.ref .type)))))

def tupleElementType : Body .tuple_element_type Node :=
  .choice (.tag ⟨"rest", by decide⟩ (.ref .rest_type))
    (.tag ⟨"element", by decide⟩ (.ref .optional_type))

def Node.namedMember (ctx : Initial.Context) (dots : Option Node) (name : Node)
    (question : Option Node) (value : Node) : Node :=
  Node.inContext ctx ⟨(dots.getD name).span.start, value.span.stop⟩ .namedTupleMember
    (.optional dots (.child name (.optional question (.child value .nil))))

def namedTuplePart (label : Alternative .named_tuple_member)
    (marker : Body .named_tuple_member (Option Node)) : Body .named_tuple_member (Node × Option Node × Node) :=
  .tag label (.map (fun (n, q, _, value) => (n, q, value))
    (.seq (.ref .property_identifier) (.seq marker
      (.seq (tok .colon) (.cut (tupleOperand (.ref .tuple_element_type)))))))

def namedTupleMember : Body .named_tuple_member Node :=
  let rest : Body .named_tuple_member Node :=
    .tag ⟨"rest", by decide⟩ (tokenNode .ellipsis .dotDotDotToken .nil)
  let optional := namedTuplePart ⟨"optional", by decide⟩
    (.map some (tokenNode .question .questionToken .nil))
  let plain := namedTuplePart ⟨"name", by decide⟩ (.map (fun _ => none) .here)
  .mapWithContext (fun ctx (dots, name, q, value) => Node.namedMember ctx dots name q value)
    (.seq (opt rest) (.choice optional plain))

def tupleNameAhead : Body .tuple_element Unit :=
  .look (.seq (opt (tok .ellipsis)) (.seq (.name .normal .property)
    (.seq (opt (tok .question)) (tok .colon))))

def tupleElement : Body .tuple_element Node :=
  .choice (.tag ⟨"named", by decide⟩ (.map Prod.snd
      (.seq tupleNameAhead (.cut (.ref .named_tuple_member)))))
    (.tag ⟨"unnamed", by decide⟩ (.ref .tuple_element_type))

def tupleItem : Body .tuple_type (List Node) :=
  let start := typeStart (r := .tuple_type) (.validate (fun ctx t =>
    if !ctx.flags.typeProbe && t.kind == .comma then some t.span.start else none) (.peek .normal))
  let item : Body .tuple_type Node := .map Prod.snd (.seq start (.ref .tuple_element))
  let probe : Body .tuple_type Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let adjacent := Initial.Form.map Prod.snd (.seq probe item)
  .map (fun (n, ns) => n :: ns) (.seq (.choice missingTypeArgument item) (.many adjacent))

def tupleType : Body .tuple_type Node :=
  .tag ⟨"brackets", by decide⟩ (.mapWithContext (fun ctx e =>
    let items : Initial.Items Node := ⟨e.value.span, e.value.values.flatten, e.value.trailingComma⟩
    Node.inContext ctx e.span .tupleType (.many items .nil))
    (.delimited (tok .leftBracket) (.commaItems tupleItem true true)
      (typeClose .rightBracket (requiredRight .rightBracket))))

end Spec.TypeScript.Full
