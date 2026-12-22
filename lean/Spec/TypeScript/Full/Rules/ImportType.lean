import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (Enclosed opt tok)

def importTypeHead : Body .import_type_body (Token × Enclosed (Node × Option Node)) :=
  .tag ⟨"parentheses", by decide⟩ (.seq (typeKeyword .kwImport)
    (.cut (.delimited (requiredRight .leftParen)
      (.seq (.ref .type) (opt (.ref .import_type_attributes)))
      (typeClose .rightParen (requiredRight .rightParen)))))

def importQualifier : Body .import_type_body Node :=
  .tag ⟨"qualifier", by decide⟩ (.map Prod.snd
    (.seq (tok .dot) (.cut (requiredProperty (.ref .entity_name)))))

def Node.imported (ctx : Initial.Context) (span : Span) (arg : Node)
    (attrs name : Option Node) (args : Option Delimited) : Node :=
  .inContext ctx span .importType (.child arg (.optional attrs (.optional name
    (.optionalMany (args.map Delimited.items) (.flag false .nil)))))

def Node.typeOfImport (start : Nat) : Node → Node
  | .mk span .importType fields flags =>
    let .child arg (.optional attrs (.optional name (.optionalMany args (.flag _ .nil)))) := fields
    .mk ⟨start, span.stop⟩ .importType (.child arg (.optional attrs (.optional name
      (.optionalMany args (.flag true .nil))))) flags
  | n => n

def importTypeBody : Body .import_type_body Node :=
  .mapWithContext (fun ctx ((kw, e), name, args, stop) =>
    Node.imported ctx ⟨kw.span.start, stop⟩ e.value.1 e.value.2 name args)
    (.seq importTypeHead (.seq (opt importQualifier)
      (.seq (opt (attachedTypeArguments ⟨"arguments", by decide⟩)) .here)))

def importType : Body .import_type Node :=
  .choice (.tag ⟨"plain", by decide⟩ (.ref .import_type_body))
    (.tag ⟨"typeof", by decide⟩ (.map (fun (t, n) => Node.typeOfImport t.span.start n)
      (.seq (typeKeyword .kwTypeof) (.ref .import_type_body))))

end Spec.TypeScript.Full
