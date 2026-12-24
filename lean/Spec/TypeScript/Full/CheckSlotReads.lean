import Spec.TypeScript.Full.CheckRoleSlots
import Spec.TypeScript.Full.CheckNamespace
import Spec.TypeScript.Full.CheckPlacement
import Spec.TypeScript.Full.CheckImportClause
import Spec.TypeScript.Full.CheckImportArgument
import Spec.TypeScript.Full.CheckAmbient

namespace Spec.TypeScript.Full

def CheckView.Payload.flagged : CheckView.Payload → Bool
  | .flag b => b
  | _ => false

def CheckView.Payload.word : CheckView.Payload → Option TokenKind
  | .token k => k
  | _ => none

def Node.slotFlag (n : Node) (k : Nat) : Bool :=
  (CheckView.fields n)[k]?.any (·.value.flagged)

def Node.slotToken (n : Node) (k : Nat) : Option TokenKind :=
  (CheckView.fields n)[k]?.bind (·.value.word)

theorem misplaced_eq (n : Node) : misplacedElement n =
    match n.kind with
    | .importDeclaration | .importEqualsDeclaration => some ⟨"import", by decide⟩
    | .exportDeclaration => some ⟨"export", by decide⟩
    | .exportAssignment =>
      if n.slotFlag 1 then some ⟨"assignment", by decide⟩ else some ⟨"default", by decide⟩
    | .moduleDeclaration =>
      if n.ambientModule then some ⟨"module", by decide⟩ else some ⟨"namespace", by decide⟩
    | _ => none := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | optionalMany _ rest => cases rest; rfl

theorem type_specifier_eq (n : Node) :
    typeSpecifier n = ((n.kind == .importSpecifier || n.kind == .exportSpecifier) &&
      n.slotFlag 0) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> first | rfl | (cases fs; rfl)

theorem type_module_eq (n : Node) (on : n.kind = .exportDeclaration) :
    n.typeOnlyModule = n.slotFlag 1 := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases on
  cases fs with
  | optionalMany _ rest => cases rest; rfl

theorem type_import_eq (n : Node) (on : n.kind = .importDeclaration) :
    n.typeOnlyModule = (n.atRole "importClause").any
      (fun c => c.kind == .importClause && c.slotFlag 0) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases on
  cases fs with
  | optionalMany v rest => cases rest with
    | optional clause rest =>
      have got : (Node.mk s .importDeclaration (.optionalMany v (.optional clause rest))
          flags).atRole "importClause" = clause := by
        rw [CheckView.atRole_eq, (CheckView.lookup (k := 1) (cell := ⟨"importClause", _⟩) rfl).1]
        cases clause <;> rfl
      rw [got]
      cases clause with
      | none => rfl
      | some c =>
        obtain ⟨s, k, fs, flags⟩ := c
        cases k <;> first | rfl | (cases fs; rfl)

theorem import_target_eq (src : Source) (n : Node) :
    importTarget src n = (n.kind == .importKeyword || (n.kind == .metaProperty &&
      (n.slotToken 0 == some .kwImport && (n.atRole "name").any (·.identifierIs src "defer")))) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | token t _ rest =>
    cases rest with
    | child key final => cases final; cases t <;> rfl

def Node.magnitude (n : Node) : Option Kind :=
  if n.kind == .prefixUnaryExpression then
    if n.slotToken 0 == some .minus then (n.atRole "operand").map Node.kind else none
  else some n.kind

def Kind.numeric (k : Kind) : Bool := k == .numericLiteral || k == .bigIntLiteral

theorem ambient_number_eq (n : Node) : ambientNumber n = n.magnitude.any Kind.numeric := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | token t _ rest =>
    cases rest with
    | child key final => cases final; cases t <;> rfl

theorem enum_index_eq (n : Node) : enumIndex n =
    ((n.kind == .stringLiteral || n.kind == .noSubstitutionTemplateLiteral) ||
      n.magnitude.any (· == .numericLiteral)) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | token t _ rest =>
    cases rest with
    | child key final => cases final; cases t <;> rfl

abbrev ClauseAnswer := Option (Alternative .import_clause_check × Span)

def deferredClause (n : Node) : ClauseAnswer :=
  if n.hasRole "name" then some (⟨"defer_default", by decide⟩, n.span)
  else if (n.atRole "namedBindings").any (·.kind == .namedImports) then
    some (⟨"defer_named", by decide⟩, n.span)
  else none

def typedClause (env : CheckEnv) (n : Node) : ClauseAnswer :=
  (n.atRole "namedBindings").bind fun names =>
    if n.hasRole "name" then some (⟨"type_default", by decide⟩, n.span)
    else ((names.childrenAt "elements").find? typeSpecifier).bind fun bad =>
      (env.firstToken bad).map fun s => (⟨"type_import", by decide⟩, s)

theorem clause_eq (env : CheckEnv) (n : Node) (on : n.kind = .importClause) :
    clauseIssue env n =
      if n.slotToken 1 == some .kwDefer then deferredClause n
      else if n.slotToken 1 == some .kwType then typedClause env n else none := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases on
  cases fs with
  | flag _ rest =>
    cases rest with
    | optionalToken phase _ rest =>
      cases rest with
      | optional name rest =>
        cases rest with
        | optional names rest =>
          cases rest
          cases phase with
          | none => rfl
          | some word =>
            cases word <;> try rfl
            case kwDefer =>
              cases name <;> cases names <;> try rfl
              rename_i names
              change (do
                guard ((some names).any (·.kind == .namedImports))
                return (⟨"defer_named", by decide⟩, s) : ClauseAnswer) =
                if (some names).any (·.kind == .namedImports) then
                  some (⟨"defer_named", by decide⟩, s) else none
              cases (some names).any (·.kind == .namedImports) <;> rfl
            case kwType =>
              cases name <;> cases names <;> try rfl
              rename_i names
              change (do
                let bad ← (names.childrenAt "elements").find? typeSpecifier
                return (⟨"type_import", by decide⟩, ← env.firstToken bad) : ClauseAnswer) =
                ((names.childrenAt "elements").find? typeSpecifier).bind fun bad =>
                  (env.firstToken bad).map fun s => (⟨"type_import", by decide⟩, s)
              cases (names.childrenAt "elements").find? typeSpecifier with
              | none => rfl
              | some bad =>
                change (do return (⟨"type_import", by decide⟩, ← env.firstToken bad) : ClauseAnswer) =
                  (env.firstToken bad).map fun s => (⟨"type_import", by decide⟩, s)
                cases env.firstToken bad <;> rfl

theorem alias_eq (n : Node) (on : n.kind = .importEqualsDeclaration) (answer : ClauseAnswer) :
    (match n with
      | .mk _ .importEqualsDeclaration (.optionalMany _ (.child _ (.flag true _))) _ => answer
      | _ => none) = if n.slotFlag 2 then answer else none := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases on
  cases fs with
  | optionalMany _ rest =>
    cases rest with
    | child _ rest =>
      cases rest with
      | flag b _ => cases b <;> rfl

end Spec.TypeScript.Full
