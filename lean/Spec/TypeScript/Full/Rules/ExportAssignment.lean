import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.ModuleAttributes

namespace Spec.TypeScript.Full

open Initial (tok)

def exportValue {r} (label : Alternative r) (equals : Bool) : Body r Node :=
  let marker : Body r Token := if equals then tok .equal
    else .map Prod.fst (.seq (typeKeyword .kwDefault) (.negative defaultFollow))
  .tag label (.mapWithContext (fun ctx (kw, _, expr, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .exportAssignment
      (.optionalMany none (.flag equals (.child expr .nil))))
    (.seq (typeKeyword .kwExport) (.within .exportBody (.seq marker
      (.seq (.within .freshAssignment (.choice (.ref .assignment_expression) missingExpression))
        (checkedStop (.ref .terminator)))))))

def exportDefault : Body .export_default Node :=
  exportValue ⟨"expression", by decide⟩ false

def exportAssignment : Body .export_assignment Node :=
  exportValue ⟨"equals", by decide⟩ true

def namespaceExportDeclaration : Body .namespace_export_declaration Node :=
  .tag ⟨"namespace", by decide⟩ (.mapWithContext (fun ctx (kw, _, _, name, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .namespaceExportDeclaration
      (.optionalMany none (.child name .nil)))
    (.seq (typeKeyword .kwExport) (.seq (typeKeyword .kwAs) (.seq (moduleKeyword .kwNamespace)
      (.seq moduleIdentifier (checkedStop (.ref .terminator)))))))

end Spec.TypeScript.Full
