import Spec.TypeScript.Full.CheckAbrupt
import Spec.TypeScript.Full.CheckDialect
import Spec.TypeScript.Full.CheckJump
import Spec.TypeScript.Full.CheckTarget
import Spec.TypeScript.Full.CheckOperator
import Spec.TypeScript.Full.CheckMeta
import Spec.TypeScript.Full.CheckSuper
import Spec.TypeScript.Full.CheckPattern
import Spec.TypeScript.Full.CheckObject
import Spec.TypeScript.Full.CheckResource
import Spec.TypeScript.Full.CheckParameter
import Spec.TypeScript.Full.CheckReceiver
import Spec.TypeScript.Full.CheckSuspension
import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckMethod
import Spec.TypeScript.Full.CheckHeritage
import Spec.TypeScript.Full.CheckPrivate
import Spec.TypeScript.Full.CheckField
import Spec.TypeScript.Full.CheckDecorator
import Spec.TypeScript.Full.CheckModifier
import Spec.TypeScript.Full.CheckMember
import Spec.TypeScript.Full.CheckClassPair
import Spec.TypeScript.Full.CheckOverload
import Spec.TypeScript.Full.CheckGeneric
import Spec.TypeScript.Full.CheckAngleList
import Spec.TypeScript.Full.CheckTuple
import Spec.TypeScript.Full.CheckTypeContext
import Spec.TypeScript.Full.CheckPredicate
import Spec.TypeScript.Full.CheckIndex
import Spec.TypeScript.Full.CheckTypeOperator
import Spec.TypeScript.Full.CheckPlacement
import Spec.TypeScript.Full.CheckAmbient
import Spec.TypeScript.Full.CheckAmbientModule
import Spec.TypeScript.Full.CheckNamespace
import Spec.TypeScript.Full.CheckImportClause
import Spec.TypeScript.Full.CheckImportArgument
import Spec.TypeScript.Full.CheckAttribute
import Spec.TypeScript.Full.CheckRegex
import Spec.TypeScript.Full.CheckVariable
import Spec.TypeScript.Full.CheckDynamicName
import Spec.TypeScript.Full.CheckForm

namespace Spec.TypeScript.Full

def syntaxChecks : List SyntaxCheck :=
  directiveChecks ++ strictChecks ++ jumpChecks ++ abruptChecks ++ loopChecks ++
    targetChecks ++ operatorChecks ++
    metaChecks ++ superChecks ++
    patternChecks ++
    objectChecks ++
    resourceChecks ++
    parameterChecks ++
    receiverChecks ++ suspensionChecks ++
    accessorChecks ++ methodChecks ++
    heritageChecks ++ privateChecks ++
    fieldChecks ++ decoratorChecks ++
    modifierChecks ++
    memberChecks ++ classPairChecks ++
    overloadChecks ++
    genericChecks ++ angleListChecks ++
    tupleChecks ++ typeContextChecks ++
    predicateChecks ++ indexChecks ++
    typeOperatorChecks ++
    placementChecks ++
    ambientChecks ++
    ambientModuleChecks ++ namespaceChecks ++
    importClauseChecks ++ importArgumentChecks ++
    attributeChecks ++
    regexChecks ++
    variableChecks ++ localChecks ++ dialectChecks ++
    dynamicNameChecks ++ formChecks

def checkAlternatives : List (Rule × String) :=
  syntaxChecks.map fun c => (c.rule, c.alternative.val)

theorem checkAlternatives_unique : checkAlternatives.Nodup := by decide +kernel

abbrev CheckedError := Sum FileError SyntaxIssue

variable {src : Source} {kind : FileKind}

def SourceFile.check (f : SourceFile src kind) : Option SyntaxIssue :=
  f.checkWith syntaxChecks

def parseChecked (src : Source) (kind : FileKind) : Except CheckedError (SourceFile src kind) :=
  match parseFile src kind with
  | .error reason => .error (.inl reason)
  | .ok file =>
    match file.check with
    | none => .ok file
    | some issue => .error (.inr issue)

theorem parseChecked_success {file : SourceFile src kind} :
    parseChecked src kind = .ok file ↔
      parseFile src kind = .ok file ∧ candidates syntaxChecks file.env file.tree = [] := by
  constructor
  · intro h
    unfold parseChecked at h
    cases hp : parseFile src kind with
    | error e => simp [hp] at h
    | ok f =>
      cases hc : f.check with
      | some i => simp [hp, hc] at h
      | none =>
        simp [hp, hc] at h
        subst file
        exact ⟨rfl, firstIssue_none.mp hc⟩
  · rintro ⟨hp, hc⟩
    have h : file.check = none := firstIssue_none.mpr hc
    simp [parseChecked, hp, h]

theorem parseChecked_issue {i : SyntaxIssue} :
    parseChecked src kind = .error (.inr i) ↔
      ∃ f, parseFile src kind = .ok f ∧ f.check = some i := by
  cases h : parseFile src kind with
  | error e => simp [parseChecked, h]
  | ok f => cases hc : f.check <;> simp [parseChecked, h, hc]

theorem parseChecked_parse {e : FileError} :
    parseChecked src kind = .error (.inl e) ↔ parseFile src kind = .error e := by
  cases h : parseFile src kind with
  | error e => simp [parseChecked, h]
  | ok f => cases hc : f.check <;> simp [parseChecked, h, hc]

end Spec.TypeScript.Full
