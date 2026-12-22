import Spec.TypeScript.Full.Rules.TypeParameter

namespace Spec.TypeScript.Full

open Initial (Items tok)

def moduleExportName : Body .module_export_name Node :=
  .choice (.tag ⟨"name", by decide⟩ (.ref .identifier_or_keyword))
    ((stringLeaf (r := .module_export_name) ⟨"string", by decide⟩).form .normal)

def moduleNameToken (t : Token) : Bool :=
  propertyWord t || t.kind == .stringLiteral

def specifierName {r} : Body r (Token × Node) :=
  .seq (.peek .normal) (.ref .module_export_name)

def requiredSpecifierName {r} : Body r (Token × Node) :=
  .seq (.validate (fun _ t =>
    if moduleNameToken t || t.kind == .eof then none else some t.span.start) (.peek .normal))
    (.cut (.ref .module_export_name))

def aliasNames {r} : Body r (Node × Token × Node) :=
  .map (fun (key, _, name) => (key, name))
    (.seq (.ref .module_export_name) (.seq (typeKeyword .kwAs) requiredSpecifierName))

def wordAlias {r} (word : TokenKind) : Body r (Node × Token × Node) :=
  let key : Body r Node := .map Prod.snd (.seq (nextKind word) (.ref .module_export_name))
  .map (fun (n, _, name) => (n, name)) (.seq key (.seq (tok .kwAs) specifierName))

def aliasedSpecifier {r} (isType : Bool) : Body r (Node × Token × Node) :=
  if isType then
    .map Prod.snd (.seq (tok .kwType) (.choice (wordAlias .kwAs)
      (.map Prod.snd (.seq (.negative (tok .kwAs)) aliasNames))))
  else .choice (wordAlias .kwType) (.map Prod.snd (.seq (.negative (tok .kwType)) aliasNames))

structure Specifier where
  start : Nat
  isTypeOnly : Bool
  property : Option Node
  token : Token
  name : Node

def aliasPart {r} (label : Alternative r) (isType : Bool) : Body r Specifier :=
  .tag label (.map (fun (t, key, word, name) => ⟨t.span.start, isType, some key, word, name⟩)
    (.seq (.peek .normal) (aliasedSpecifier isType)))

def specifierParts {r} (value aliasLabel typed typeAlias : Alternative r) : Body r Specifier :=
  let typedName : Body r Specifier := .tag typed (.map (fun (t, word, name) =>
    ⟨t.span.start, true, none, word, name⟩) (.seq (tok .kwType) specifierName))
  let plainName : Body r Specifier := .tag value (.map (fun (t, name) =>
    ⟨t.span.start, false, none, t, name⟩) specifierName)
  .choice (aliasPart typeAlias true) (.choice (aliasPart aliasLabel false) (.choice typedName plainName))

def Specifier.issue (isImport : Bool) (ctx : Initial.Context) (part : Specifier) : Option Nat :=
  if isImport && part.token.kind != .privateIdentifier && !typeParameterName ctx part.token then
    some part.token.span.start
  else none

def Specifier.build (isImport : Bool) (ctx : Initial.Context) (part : Specifier) : Node :=
  let span : Span := ⟨part.start, part.name.span.stop⟩
  let fields : Fields Node Kind.importSpecifier.layout :=
    .flag part.isTypeOnly (.optional part.property (.child part.name .nil))
  if isImport then Node.inContext ctx span .importSpecifier fields
  else Node.inContext ctx span .exportSpecifier fields

def specifier {r} (isImport : Bool) (value aliasLabel typed typeAlias : Alternative r) : Body r Node :=
  .mapWithContext (Specifier.build isImport)
    (.validate (Specifier.issue isImport) (specifierParts value aliasLabel typed typeAlias))

def importSpecifier : Body .import_specifier Node :=
  specifier true ⟨"value", by decide⟩ ⟨"alias", by decide⟩ ⟨"type", by decide⟩ ⟨"type_alias", by decide⟩

def exportSpecifier : Body .export_specifier Node :=
  specifier false ⟨"value", by decide⟩ ⟨"alias", by decide⟩ ⟨"type", by decide⟩ ⟨"type_alias", by decide⟩

def specifierList {r} (item : Body r Node) : Body r (Initial.Enclosed (Items Node)) :=
  let member : Body r Node := .map Prod.snd
    (.seq (.negative (.seq (tok .kwFrom) (tok .stringLiteral))) item)
  .delimited (tok .leftBrace) (.commaItems member true true) (requiredRight .rightBrace)

def namedImports : Body .named_imports Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .namedImports (.many e.value .nil))
    (specifierList (.ref .import_specifier)))

def namedExports : Body .named_exports Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .namedExports (.many e.value .nil))
    (specifierList (.ref .export_specifier)))

end Spec.TypeScript.Full
