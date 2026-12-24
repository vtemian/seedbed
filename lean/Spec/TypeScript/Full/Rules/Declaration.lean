import Spec.TypeScript.Full.Rules.Enum
import Spec.TypeScript.Full.Rules.ExportAssignment
import Spec.TypeScript.Full.Rules.ImportDeclaration
import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.Namespace
import Spec.TypeScript.Full.Rules.TypeDeclaration
import Spec.TypeScript.Full.Rules.TypeMember
import Spec.TypeScript.Full.Rules.Variable
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial (Items tok)

def exportLead : TokenKind → Bool
  | .equal | .star | .leftBrace | .kwDefault | .kwAs | .at => true
  | _ => false

def declarationPrefixStep (word next : Token) : Bool :=
  match word.kind with
  | .kwAbstract | .kwAccessor | .kwAsync | .kwPrivate | .kwProtected | .kwPublic
  | .kwReadonly => !next.precedingLineBreak
  | .kwDeclare => !next.precedingLineBreak && next.kind != .kwType
  | .kwExport => !exportLead next.kind && next.kind != .kwType
  | .kwStatic => true
  | _ => false

def declarationPrefix {r} : Body r Token :=
  .map Prod.fst (.guard (fun _ (word, next) => declarationPrefixStep word next)
    (.seq (.name .normal .property) (.peek .normal)))

def declarationLead {r} : Body r Token :=
  let named : Body r Token := .map Prod.fst
    (.seq (.choice (tok .kwType) (tok .kwInterface))
      (.guard (fun _ t => !t.precedingLineBreak) referenceToken))
  let declared : Body r Token := .map Prod.fst
    (.seq (tok .kwDeclare) (.guard (fun _ t => !t.precedingLineBreak) (tok .kwType)))
  let direct : Body r Token := .guard (fun _ t => exportLead t.kind) (.peek .normal)
  let typed : Body r Token := .map Prod.fst (.seq (tok .kwType)
    (.choice direct (.guard (fun _ t => !t.precedingLineBreak) referenceToken)))
  let exported : Body r Token := .map Prod.fst (.seq (tok .kwExport) (.choice direct typed))
  let enumeration : Body r Token :=
    .choice (tok .kwEnum) (.map Prod.fst (.seq (tok .kwConst) (tok .kwEnum)))
  let space : Body r Token := .map Prod.fst
    (.seq (.choice (tok .kwModule) (tok .kwNamespace))
      (.guard (fun _ t => !t.precedingLineBreak) (.choice referenceToken (tok .stringLiteral))))
  let augmentation : Body r Token := .map Prod.fst
    (.seq (tok .kwGlobal) (.choice (tok .leftBrace) (.choice (tok .identifier) (tok .kwExport))))
  let imported : Body r Token := .map Prod.fst
    (.seq (tok .kwImport) (.guard (fun _ t => staticImportStart t) (.peek .normal)))
  .choice (.choice (tok .kwFunction) (tok .kwClass)) (.choice named (.choice declared (.choice exported
    (.choice enumeration (.choice space (.choice augmentation (.choice imported variableLead)))))))

def declarationStart {r} : Body r Unit :=
  .look (.choice (tok .at) (.map Prod.snd (.seq (.many declarationPrefix) declarationLead)))

def declarationWorker {r} (exported : Option Bool) (isAsync : Bool) : Body r Node :=
  let functionPart : Body r Node := .map Prod.snd (.seq (nextKind .kwFunction)
    (.within (.declarationHead exported isAsync) (.ref .function_declaration)))
  let classPart : Body r Node := .map Prod.snd (.seq (nextKind .kwClass)
    (.within (.declarationHead exported false) (.ref .class_declaration)))
  .choice (.choice (.choice functionPart classPart)
      (.choice (.ref .type_alias_declaration) (.ref .interface_declaration)))
    (.choice (.choice (.ref .enum_declaration) (.ref .module_declaration))
      (.choice (.choice (.ref .import_equals_declaration) (.ref .import_declaration))
        (.choice (.choice (.ref .export_default) (.ref .export_assignment))
          (.choice (.choice (.ref .namespace_export_declaration) (.ref .export_declaration))
            (.ref .variable_statement)))))

def ambientModifier : Node → Node
  | .mk span kind fields flags => .mk span kind fields { flags with ambient := true }

def declarationModifiers (mods : Items Node) : Node → Node
  | .mk span .classDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .classDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .functionDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .functionDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .variableStatement (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .variableStatement (.optionalMany (some mods) fs) flags
  | .mk span .typeAliasDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .typeAliasDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .interfaceDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .interfaceDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .enumDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .enumDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .moduleDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .moduleDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .importEqualsDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .importEqualsDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .importDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .importDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .exportDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .exportDeclaration (.optionalMany (some mods) fs) flags
  | .mk span .exportAssignment (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .exportAssignment (.optionalMany (some mods) fs) flags
  | .mk span .namespaceExportDeclaration (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods span) .namespaceExportDeclaration (.optionalMany (some mods) fs) flags
  | n => n

def exportModifier (ms : Items Node) : Option Bool :=
  if ms.values.any (fun n => n.kind == .exportKeyword) then
    some (ms.values.any (fun n => n.kind == .defaultKeyword))
  else none

def modifiedDeclaration {r} (exported : Option Bool) (ambient isAsync : Bool) : Body r Node :=
  let mods : Body r (Items Node) := .guard (fun _ ms =>
    (exportModifier ms == exported &&
      (ms.values.any fun n => n.kind == .declareKeyword) == ambient) &&
      (ms.values.any fun n => n.kind == .asyncKeyword) == isAsync) modifierGroups
  let plain : Body r Node := declarationWorker exported isAsync
  let worker : Body r Node := if ambient then .within .ambient plain else plain
  .map (fun (ms, n) =>
    let applied := if ambient then { ms with values := ms.values.map ambientModifier } else ms
    declarationModifiers applied n) (.seq mods (.cut worker))

def modifiedStatement {r} (exported : Option Bool) : Body r Node :=
  let pick (ambient : Bool) : Body r Node :=
    .choice (modifiedDeclaration exported ambient false) (modifiedDeclaration exported ambient true)
  .choice (pick false) (pick true)

def exportedDeclaration : Body .exported_declaration Node :=
  .choice (.tag ⟨"default", by decide⟩ (modifiedStatement (some true)))
    (.tag ⟨"named", by decide⟩ (modifiedStatement (some false)))

def declaration : Body .declaration Node :=
  .tag ⟨"statement", by decide⟩ (.map Prod.snd (.seq declarationStart
    (.choice (.ref .exported_declaration) (.choice (declarationWorker none false) (modifiedStatement none)))))

end Spec.TypeScript.Full
