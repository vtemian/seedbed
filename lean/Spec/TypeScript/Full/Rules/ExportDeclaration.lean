import Spec.TypeScript.Full.Rules.ModuleAttributes

namespace Spec.TypeScript.Full

open Initial (opt tok)

def namespaceExport : Body .namespace_export Node :=
  .tag ⟨"star", by decide⟩ (.mapWithContext (fun ctx (star, _, _, name) =>
    Node.inContext ctx ⟨star.span.start, name.span.stop⟩ .namespaceExport (.child name .nil))
    (.seq (tok .star) (.seq (typeKeyword .kwAs) requiredSpecifierName)))

def exportClause : Body .export_clause Node :=
  .choice (.tag ⟨"named", by decide⟩ (.ref .named_exports))
    (.tag ⟨"namespace", by decide⟩ (.ref .namespace_export))

structure ExportSource where
  specifier : Node
  attributes : Option Node

def exportSource : Body .export_declaration ExportSource :=
  .map (fun (n, attrs) => ⟨n, attrs⟩) (.seq moduleFrom (opt (attachedAttributes false)))

def exportFrom (required : Bool) : Body .export_declaration (Option ExportSource) :=
  if required then .map some exportSource
  else opt (.map Prod.snd (.seq (nextKind .kwFrom) exportSource))

def Node.reExport (ctx : Initial.Context) (span : Span) (typed : Bool) (clause : Option Node)
    (source : Option ExportSource) : Node :=
  Node.inContext ctx span .exportDeclaration
    (.optionalMany none (.flag typed (.optional clause (.optional (source.map ExportSource.specifier)
      (.derived (.optional (source.bind ExportSource.attributes) .nil))))))

def exportPart (label : Alternative .export_declaration)
    (clause : Body .export_declaration (Option Node)) (required : Bool) : Body .export_declaration Node :=
  .tag label (.mapWithContext (fun ctx (kw, phase, names, source, stop) =>
    Node.reExport ctx ⟨kw.span.start, stop⟩ phase.isSome names source)
    (.seq (typeKeyword .kwExport) (.within .exportBody (.seq (opt (typeKeyword .kwType))
      (.seq clause (.seq (exportFrom required) (checkedStop (.ref .terminator))))))))

def exportDeclaration : Body .export_declaration Node :=
  let names (start : TokenKind) : Body .export_declaration (Option Node) :=
    .map (fun (_, n) => some n) (.seq (nextKind start) (.ref .export_clause))
  let star : Body .export_declaration (Option Node) :=
    .map (fun _ => none) (.seq (tok .star) (.negative (tok .kwAs)))
  .choice (exportPart ⟨"named", by decide⟩ (names .leftBrace) false)
    (.choice (exportPart ⟨"namespace", by decide⟩ (names .star) true)
      (exportPart ⟨"star", by decide⟩ star true))

end Spec.TypeScript.Full
