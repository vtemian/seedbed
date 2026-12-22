import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.qualify (ctx : Initial.Context) (left right : Node) : Node :=
  .inContext ctx ⟨left.span.start, right.span.stop⟩ .qualifiedName
    (.child left (.child right .nil))

def qualifiedName : Body .qualified_name Node :=
  let right := requiredProperty (r := .qualified_name) (.ref .property_access)
  .tag ⟨"dot", by decide⟩ (.map (fun (_, _, name) => name)
    (.seq (tok .dot) (.seq (.guard (fun _ t => t.kind != .less) (.peek .normal))
      (.validate (fun ctx name =>
        if !ctx.flags.typeProbe && name.kind == .privateIdentifier then some name.span.stop else none)
        right))))

def entityName : Body .entity_name Node :=
  let head : Body .entity_name Node := .tag ⟨"head", by decide⟩ (.ref .identifier_or_keyword)
  let right : Body .entity_name Node := .tag ⟨"qualified", by decide⟩ (.ref .qualified_name)
  let dot : Body .entity_name (Token × Token) :=
    .tag ⟨"type_dot", by decide⟩ (.seq (tok .dot) (nextKind .less))
  .mapWithContext (fun ctx (first, rest, _) => rest.foldl (Node.qualify ctx) first)
    (.seq head (.seq (.many right) (opt dot)))

def attachedTypeArguments {r} (label : Alternative r) : Body r Delimited :=
  .tag label (.map Prod.snd
    (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) (.ref .type_arguments)))

def Node.reference (ctx : Initial.Context) (name : Node) (args : Option Delimited) (stop : Nat) : Node :=
  .inContext ctx ⟨name.span.start, stop⟩ .typeReference
    (.child name (.optionalMany (args.map Delimited.items) .nil))

def typeReference : Body .type_reference Node :=
  .mapWithContext (fun ctx (name, args, stop) => Node.reference ctx name args stop)
    (.seq (.tag ⟨"entity", by decide⟩ (.ref .entity_name))
      (.seq (opt (attachedTypeArguments ⟨"arguments", by decide⟩)) .here))

end Spec.TypeScript.Full
