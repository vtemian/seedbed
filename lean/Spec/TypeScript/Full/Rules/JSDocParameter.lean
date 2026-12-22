import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.jsdocOptional (ctx : Initial.Context) (ty : Node) : Option Token → Node
  | none => ty
  | some t => .inContext ctx ⟨ty.span.start, t.span.stop⟩ .jSDocOptionalType (.child ty .nil)

def jsdocVariadic : Body .jsdoc_parameter_type Node :=
  .tag ⟨"variadic", by decide⟩ (.mapWithContext (fun ctx (t, ty) =>
    Node.inContext ctx ⟨t.span.start, ty.span.stop⟩ .jSDocVariadicType (.child ty .nil))
    (.seq (tok .ellipsis) (.cut (.ref .type_or_predicate))))

def jsdocTypedParameter : Body .jsdoc_parameter_type Node :=
  let ty := Initial.Form.choice jsdocVariadic
    (.tag ⟨"type", by decide⟩ (.map Prod.snd
      (.seq (.negative (tok .kwModule)) (.ref .type_or_predicate))))
  .mapWithContext (fun ctx (ty, eq) => Node.jsdocOptional ctx ty eq)
    (.seq ty (opt (.tag ⟨"optional", by decide⟩ (tok .equal))))

def jsdocModule : Body .jsdoc_namepath_type Token :=
  .validate (fun ctx t =>
    if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then some t.span.start else none)
    (.guard (fun _ t => t.kind == .kwModule) (.peek .normal))

def jsdocPathBoundary : Body .jsdoc_namepath_type Unit :=
  .cut (.look (.guard (fun _ t => t.leading.isEmpty) (.peek .normal)))

def jsdocNamepathType : Body .jsdoc_namepath_type Node :=
  .tag ⟨"module", by decide⟩ (.mapWithContext (fun ctx ((_, t), _) =>
    Node.inContext ctx t.span .jSDocNamepathType (.derived .nil))
    (.suffix (fun _ (kw, t) => kw.span.stop < t.span.stop)
      (.seq jsdocModule (.tok .jsdocNamepath .jsdocNamepath)) jsdocPathBoundary))

def jsdocParameterType : Body .jsdoc_parameter_type Node :=
  .within .jsdoc
    (.choice (.tag ⟨"namepath", by decide⟩ (.ref .jsdoc_namepath_type)) jsdocTypedParameter)

def Node.jsdocParameter (ctx : Initial.Context) (name : Option Node) (ty : Node) : Node :=
  .inContext ctx ⟨(name.getD ty).span.start, ty.span.stop⟩ .parameter
    (.optionalMany none (.optional none (.optional name
      (.optional none (.optional (some ty) (.optional none .nil))))))

def jsdocNamed (label : Alternative .jsdoc_parameter) (kind : TokenKind) :
    Body .jsdoc_parameter Node :=
  .tag label (.mapWithContext (fun ctx (t, _, ty) =>
    let name := Node.inContext ctx t.span .identifier (.derived .nil)
    Node.jsdocParameter ctx (some name) ty)
    (.seq (tok kind) (.cut (.seq (requiredRight .colon) (.ref .jsdoc_parameter_type)))))

def jsdocParameterStart : Body .jsdoc_parameter Unit :=
  let first : Body .jsdoc_parameter Token :=
    .guard (fun ctx t => parameterOrTypeLead ctx t.kind) (.peek .normal)
  .choice groupedTypeStart (.choice (.map (fun _ => ()) first) signedTypeStart)

def jsdocParameter : Body .jsdoc_parameter Node :=
  let unnamed : Body .jsdoc_parameter Node :=
    .tag ⟨"unnamed", by decide⟩ (.mapWithContext (fun ctx (_, ty) => Node.jsdocParameter ctx none ty)
      (.seq jsdocParameterStart (.ref .jsdoc_parameter_type)))
  .choice (jsdocNamed ⟨"this", by decide⟩ .kwThis)
    (.choice (jsdocNamed ⟨"new", by decide⟩ .kwNew) unnamed)

def Node.endsWithOptionalType : Node → Bool
  | .mk _ .parameter (.optionalMany _ fs) _ =>
    match fs with
    | .optional _ (.optional _ (.optional _ (.optional ty _))) =>
      ty.any (fun n => n.kind == .jSDocOptionalType)
  | _ => false

def jsdocListItem : Body .jsdoc_parameters Node :=
  let prefetch : Body .jsdoc_parameters Token :=
    .map Prod.fst (.seq Initial.leadingAsterisk (.look (.choice (tok .comma) (tok .rightParen))))
  .map Prod.fst (.suffix (fun ctx (n : Node) => !ctx.flags.inJSDoc && !n.endsWithOptionalType)
    (.ref .jsdoc_parameter) prefetch)

def jsdocItems (items : Initial.Items Node) : Initial.Items Node :=
  match items.trailingComma, items.values.getLast? with
  | false, some last => { items with span := ⟨items.span.start, last.span.stop⟩ }
  | _, _ => items

def jsdocParameters : Body .jsdoc_parameters Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, jsdocItems e.value⟩)
    (.delimited (tok .leftParen) (.within .type (.commaItems jsdocListItem true true))
      (typeClose .rightParen (requiredRight .rightParen))))

end Spec.TypeScript.Full
