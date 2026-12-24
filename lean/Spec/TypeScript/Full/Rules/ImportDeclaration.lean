import Spec.TypeScript.Full.Rules.ImportClause
import Spec.TypeScript.Full.Rules.TypeReference

namespace Spec.TypeScript.Full

open Initial (opt tok)

def staticImportStart (t : Token) : Bool :=
  moduleNameToken t || t.kind == .star || t.kind == .leftBrace

def staticImportKeyword {r} : Body r Token :=
  .map Prod.fst (.seq (typeKeyword .kwImport) (.guard (fun _ t => staticImportStart t) (.peek .normal)))

def externalModuleReference : Body .external_module_reference Node :=
  let head : Body .external_module_reference Token := .map Prod.snd
    (.seq (.look (.seq (tok .kwRequire) (tok .leftParen))) (typeKeyword .kwRequire))
  let body : Body .external_module_reference (Initial.Enclosed Node) :=
    .delimited (tok .leftParen) (.choice (.ref .module_specifier) missingExpression) (requiredRight .rightParen)
  .tag ⟨"require", by decide⟩ (.mapWithContext (fun ctx (kw, e) =>
    Node.inContext ctx ⟨kw.span.start, e.span.stop⟩ .externalModuleReference (.child e.value .nil))
    (.seq head (.cut body)))

def moduleRight : Body .module_reference Node :=
  let privateName : Body .module_reference Node :=
    .validate (fun _ n => some n.span.stop) (.ref .private_name)
  let name := Initial.Form.choice privateName moduleIdentifier
  .map (fun ((_, n), _) => n) (.validate (fun _ ((t, _), next) =>
    if next.any (fun word => !word.precedingLineBreak && propertyWord word) then some t.span.start else none)
    (.suffix (fun _ (t, _) => t.precedingLineBreak) (.seq (.peek .normal) name) (.peek .normal)))

def moduleReference : Body .module_reference Node :=
  let first : Body .module_reference Node := .tag ⟨"name", by decide⟩ moduleIdentifier
  let part : Body .module_reference Node := .tag ⟨"dot", by decide⟩ (.map (fun (_, _, name) => name)
    (.seq (tok .dot) (.seq (.negative (tok .less)) moduleRight)))
  let dot : Body .module_reference (Token × Token) :=
    .tag ⟨"type_dot", by decide⟩ (.seq (tok .dot) (nextKind .less))
  .choice (.tag ⟨"external", by decide⟩ (.ref .external_module_reference))
    (.mapWithContext (fun ctx (n, rest, _) => rest.foldl (Node.qualify ctx) n)
      (.seq first (.seq (.many part) (opt dot))))

def importEqualsPart (label : Alternative .import_equals_declaration) (typed : Bool) :
    Body .import_equals_declaration Node :=
  let phase := if typed then ImportPhase.typeOnly else .ordinary
  let name : Body .import_equals_declaration Node := .map Prod.fst
    (.seq (.ref .identifier_reference) (.negative (.choice (tok .kwFrom) (tok .comma))))
  .tag label (.mapWithContext (fun ctx (kw, _, n, _, target, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .importEqualsDeclaration
      (.optionalMany none (.child n (.flag typed (.child target .nil)))))
    (.seq staticImportKeyword (.seq (importPhase phase) (.seq name (.seq (requiredRight .equal)
      (.seq (.ref .module_reference) (checkedStop (.ref .terminator))))))))

def importEqualsDeclaration : Body .import_equals_declaration Node :=
  .choice (importEqualsPart ⟨"type", by decide⟩ true) (importEqualsPart ⟨"ordinary", by decide⟩ false)

def importPart (label : Alternative .import_declaration) (head : Body .import_declaration (Option Node × Node)) :
    Body .import_declaration Node :=
  .tag label (.mapWithContext (fun ctx (kw, (clause, source), attrs, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .importDeclaration
      (.optionalMany none (.optional clause (.child source (.derived (.optional attrs .nil))))))
    (.seq staticImportKeyword (.seq head (.seq (opt (attachedAttributes true)) (checkedStop (.ref .terminator))))))

def sideEffectImport : Body .import_declaration (Option Node × Node) :=
  .map (fun (_, source) => (none, source))
    (.seq (.guard (fun ctx t => !typeParameterName ctx t && t.kind != .star && t.kind != .leftBrace)
        (.peek .normal))
      (.choice (.ref .module_specifier) missingExpression))

def importDeclaration : Body .import_declaration Node :=
  let clause : Body .import_declaration (Option Node × Node) :=
    .map (fun (n, source) => (some n, source)) (.seq (.ref .import_clause) moduleFrom)
  .choice (importPart ⟨"clause", by decide⟩ clause)
    (.choice (importPart ⟨"deferred_side_effect", by decide⟩ (.map Prod.snd (.seq deferPhase sideEffectImport)))
      (importPart ⟨"side_effect", by decide⟩ sideEffectImport))

end Spec.TypeScript.Full
