import Spec.TypeScript.Full.Rules.Enum
import Spec.TypeScript.Full.Rules.ImportDeclaration
import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.Namespace
import Spec.TypeScript.Full.Rules.TypeDeclaration
import Spec.TypeScript.Full.Rules.TypeMember
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial (Items tok)

def declarationPrefixStep (word next : Token) : Bool :=
  match word.kind with
  | .kwAbstract | .kwAccessor | .kwAsync | .kwPrivate | .kwProtected | .kwPublic
  | .kwReadonly => !next.precedingLineBreak
  | .kwDeclare => !next.precedingLineBreak && next.kind != .kwType
  | .kwExport => next.kind != .kwDefault && next.kind != .at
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
  let exported : Body r Token := .map Prod.fst
    (.seq (tok .kwExport) (.choice (tok .kwDefault) (tok .at)))
  let enumeration : Body r Token :=
    .choice (tok .kwEnum) (.map Prod.fst (.seq (tok .kwConst) (tok .kwEnum)))
  let space : Body r Token := .map Prod.fst
    (.seq (.choice (tok .kwModule) (tok .kwNamespace))
      (.guard (fun _ t => !t.precedingLineBreak) (.choice referenceToken (tok .stringLiteral))))
  let augmentation : Body r Token := .map Prod.fst
    (.seq (tok .kwGlobal) (.choice (tok .leftBrace) (.choice (tok .identifier) (tok .kwExport))))
  let imported : Body r Token := .map Prod.fst
    (.seq (tok .kwImport) (.guard (fun _ t => staticImportStart t) (.peek .normal)))
  .choice named (.choice declared (.choice exported
    (.choice enumeration (.choice space (.choice augmentation imported)))))

def declarationStart {r} : Body r Unit :=
  .look (.choice (tok .at) (.map Prod.snd (.seq (.many declarationPrefix) declarationLead)))

def declarationWorker : Body .declaration Node :=
  .choice (.choice (.ref .type_alias_declaration) (.ref .interface_declaration))
    (.choice (.choice (.ref .enum_declaration) (.ref .module_declaration))
      (.choice (.ref .import_equals_declaration) (.ref .import_declaration)))

def ambientModifier : Node → Node
  | .mk span kind fields flags => .mk span kind fields { flags with ambient := true }

def declarationModifiers (mods : Items Node) : Node → Node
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
  | n => n

def modifiedDeclaration (ambient : Bool) : Body .declaration Node :=
  let mods : Body .declaration (Items Node) := .guard (fun _ ms =>
    (ms.values.any fun n => n.kind == .declareKeyword) == ambient) modifierGroups
  let worker := if ambient then Initial.Form.within .ambient declarationWorker else declarationWorker
  .map (fun (ms, n) =>
    let applied := if ambient then { ms with values := ms.values.map ambientModifier } else ms
    declarationModifiers applied n) (.seq mods (.cut worker))

def declaration : Body .declaration Node :=
  .tag ⟨"statement", by decide⟩ (.map Prod.snd (.seq declarationStart
    (.choice declarationWorker (.choice (modifiedDeclaration false) (modifiedDeclaration true)))))

end Spec.TypeScript.Full
