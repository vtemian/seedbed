import Spec.TypeScript.Full.CheckAmbientModule
import Spec.TypeScript.Full.CheckModuleSteps

namespace Spec.TypeScript.Full.AmbientModules

abbrev Answer := Option (Alternative .ambient_module_check × Span)

def token (env : CheckEnv) (n : Node) : Option Span := OperandCheck.tokenAt env n.span.start

def text (src : Source) (span : Span) : Option (List Nat) :=
  (replayStringLiteral src span).map (·.value)

def plain (env : CheckEnv) (name : Node) (path : List Ancestor) : Answer :=
  (text env.src name.span).bind fun value =>
    if value.count 42 > 1 then some (⟨"pattern", by decide⟩, name.span)
    else (path.head?.map (·.parent.kind)).bind fun owner =>
      if owner == .sourceFile then
        if relativeName value then some (⟨"relative", by decide⟩, name.span) else none
      else some (⟨"nested", by decide⟩, name.span)

def named (env : CheckEnv) (n name : Node) (path : List Ancestor) : Answer :=
  if n.flags.globalAugmentation then
    if n.flags.ambient then
      if augmentation env path then none else some (⟨"augmentation", by decide⟩, name.span)
    else some (⟨"global", by decide⟩, name.span)
  else if n.flags.ambient then
    if augmentation env path then none else plain env name path
  else some (⟨"quoted", by decide⟩, name.span)

def module (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  if n.hasModifier .exportKeyword then
    (token env n).map fun s => (⟨"exported", by decide⟩, s)
  else (n.atRole "name").bind fun name => named env n name path

def augmented (env : CheckEnv) (n : Node) : Answer :=
  if n.kind == .exportDeclaration || n.kind == .exportAssignment then
    (token env n).map fun s => (⟨"augmentation_export", by decide⟩, s)
  else if n.kind == .importDeclaration || n.externalSpecifier.isSome then
    (token env n).map fun s => (⟨"augmentation_import", by decide⟩, s)
  else none

def referenced (env : CheckEnv) (n : Node) : Answer :=
  n.externalSpecifier.bind fun spec =>
    if spec.kind == .stringLiteral then
      (text env.src spec.span).bind fun value =>
        if relativeName value then some (⟨"relative_reference", by decide⟩, n.span) else none
    else none

def contained (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  if (path.head?.map (·.parent.kind)) == some .moduleBlock then
    (path[1]?.map Ancestor.parent).bind fun owner =>
      if owner.ambientModule then
        if augmentation env (path.drop 2) then
          if owner.flags.globalAugmentation then augmented env n else none
        else referenced env n
      else none
  else none

def steps (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  if n.ambientModule then module env n path else contained env n path

private def late (env : CheckEnv) (name : Node) (path : List Ancestor) : Answer := do
  let value := (← replayStringLiteral env.src name.span).value
  if value.count 42 > 1 then return (⟨"pattern", by decide⟩, name.span)
  if (← path.head?).parent.kind != .sourceFile then return (⟨"nested", by decide⟩, name.span)
  guard (relativeName value)
  return (⟨"relative", by decide⟩, name.span)

private theorem late_eq (env : CheckEnv) (name : Node) (path : List Ancestor) :
    late env name path = plain env name path := by
  rw [late, plain, text]
  cases replayStringLiteral env.src name.span with
  | none => rfl
  | some lit =>
    dsimp only [Option.bind_eq_bind, Option.map_some, Option.bind_some]
    by_cases many : lit.value.count 42 > 1
    · rw [ite_eq_left many, ite_eq_left many]
      rfl
    · rw [ite_eq_right many, ite_eq_right many]
      cases path with
      | nil => rfl
      | cons a outer =>
        dsimp only [List.head?_cons, Option.map_some, Option.bind_some]
        rw [bne]
        cases a.parent.kind == .sourceFile <;> cases relativeName lit.value <;> rfl

private theorem module_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    moduleNameIssue env ⟨n, path⟩ = module env n path := by
  have shape : moduleNameIssue env ⟨n, path⟩ = (do
      if n.hasModifier .exportKeyword then return (⟨"exported", by decide⟩, ← token env n)
      let name ← n.atRole "name"
      let aug := augmentation env path
      if n.flags.globalAugmentation then
        if !n.flags.ambient then return (⟨"global", by decide⟩, name.span)
        guard (!aug)
        return (⟨"augmentation", by decide⟩, name.span)
      if !n.flags.ambient then return (⟨"quoted", by decide⟩, name.span)
      guard (!aug)
      late env name path) := rfl
  rw [shape, module]
  cases n.hasModifier .exportKeyword with
  | true => cases token env n <;> rfl
  | false =>
    cases n.atRole "name" with
    | none => rfl
    | some name =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      rw [named, late_eq]
      cases n.flags.globalAugmentation <;> cases n.flags.ambient <;>
        cases augmentation env path <;> rfl

private theorem inside (env : CheckEnv) (n : Node) : (do
    if n.kind == .exportDeclaration || n.kind == .exportAssignment then
      return (⟨"augmentation_export", by decide⟩, ← env.firstToken n)
    guard (n.kind == .importDeclaration || n.externalSpecifier.isSome)
    return (⟨"augmentation_import", by decide⟩, ← env.firstToken n) : Answer) =
      augmented env n := by
  rw [Modules.token_eq, augmented, token]
  cases n.kind == .exportDeclaration || n.kind == .exportAssignment <;>
    cases n.kind == .importDeclaration || n.externalSpecifier.isSome <;>
    cases OperandCheck.tokenAt env n.span.start <;> rfl

private theorem outside (env : CheckEnv) (n : Node) : (do
    let spec ← n.externalSpecifier
    guard (spec.kind == .stringLiteral &&
      relativeName (← replayStringLiteral env.src spec.span).value)
    return (⟨"relative_reference", by decide⟩, n.span) : Answer) = referenced env n := by
  rw [referenced]
  cases n.externalSpecifier with
  | none => rfl
  | some spec =>
    simp only [Option.bind_eq_bind, Option.bind_some, text]
    cases replayStringLiteral env.src spec.span with
    | none => cases spec.kind == .stringLiteral <;> rfl
    | some lit =>
      cases spec.kind == .stringLiteral <;> cases g : relativeName lit.value <;>
        simp [guard, g]

theorem steps_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    ambientModuleIssue env ⟨n, path⟩ = steps env n path := by
  rw [steps]
  cases own : n.ambientModule with
  | true =>
    simp only [ambientModuleIssue, own, ↓reduceIte, module_eq]
  | false =>
    rw [contained]
    match path with
    | [] => simp only [ambientModuleIssue, own]; rfl
    | [a] =>
      simp only [ambientModuleIssue, own]
      change _ = if some a.parent.kind == some Kind.moduleBlock then (none : Answer) else none
      cases some a.parent.kind == some Kind.moduleBlock <;> rfl
    | a :: b :: rest =>
      have shape : ambientModuleIssue env ⟨n, a :: b :: rest⟩ = (do
          if n.ambientModule then return ← moduleNameIssue env ⟨n, a :: b :: rest⟩
          guard (a.parent.kind == .moduleBlock && b.parent.ambientModule)
          if augmentation env rest then
            guard b.parent.flags.globalAugmentation
            augmented env n
          else referenced env n) := by
        rw [← inside, ← outside]
        rfl
      rw [shape, own]
      change (do
          guard (a.parent.kind == .moduleBlock && b.parent.ambientModule)
          if augmentation env rest then
            guard b.parent.flags.globalAugmentation
            augmented env n
          else referenced env n : Answer) =
        if some a.parent.kind == some Kind.moduleBlock then
          if b.parent.ambientModule then
            if augmentation env rest then
              if b.parent.flags.globalAugmentation then augmented env n else none
            else referenced env n
          else none
        else none
      by_cases on : a.parent.kind = .moduleBlock <;> cases b.parent.ambientModule <;>
        cases augmentation env rest <;> cases b.parent.flags.globalAugmentation <;>
        simp [guard, on]

end Spec.TypeScript.Full.AmbientModules
