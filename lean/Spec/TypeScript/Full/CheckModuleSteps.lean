import Spec.TypeScript.Full.CheckSlotReads
import Spec.TypeScript.Full.CheckModifierSteps
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.Modules

theorem token_eq (env : CheckEnv) (n : Node) :
    env.firstToken n = OperandCheck.tokenAt env n.span.start := rfl

def scope (k : Kind) : Bool := k == .sourceFile || (k == .moduleBlock || k == .moduleDeclaration)

abbrev Placement := Option (Alternative .module_placement × Span)

def keyword (n : Node) : Placement :=
  if n.kind == .moduleDeclaration && (!n.flags.namespaceKeyword && !n.flags.globalAugmentation) then
    (n.atRole "name").bind fun key =>
      if key.kind == .identifier then some (⟨"keyword", by decide⟩, key.span) else none
  else none

def misplaced (env : CheckEnv) (n : Node) : Placement :=
  (OperandCheck.tokenAt env n.span.start).bind fun s =>
    (misplacedElement n).map fun k => (k, s)

def placement (env : CheckEnv) (n : Node) (path : List Ancestor) : Placement :=
  (path.head?.map Ancestor.parent).bind fun owner =>
    if scope owner.kind then keyword n else misplaced env n

private theorem scope_eq (k : Kind) :
    (k != .sourceFile && k != .moduleBlock && k != .moduleDeclaration) = !scope k := by
  rw [scope, Bool.not_or, Bool.not_or, Bool.and_assoc]
  rfl

private theorem late (n : Node) : (do
    guard (n.kind == .moduleDeclaration && !n.flags.namespaceKeyword && !n.flags.globalAugmentation)
    let name ← n.atRole "name"
    guard (name.kind == .identifier)
    return (⟨"keyword", by decide⟩, name.span) : Placement) = keyword n := by
  rw [keyword, Bool.and_assoc]
  rcases Bool.eq_false_or_eq_true (n.kind == .moduleDeclaration &&
    (!n.flags.namespaceKeyword && !n.flags.globalAugmentation)) with h | h
  · simp only [h]
    cases n.atRole "name" with
    | none => rfl
    | some key =>
      by_cases g : key.kind = .identifier <;>
        simp [guard, g]
  · simp only [h]
    rfl

private theorem early (env : CheckEnv) (n : Node) : (do
    let issue ← misplacedElement n
    let .ok t := Initial.scan env.src n.span.start .normal env.kind.mode | none
    return (issue, t.span) : Placement) = misplaced env n := by
  rw [misplaced, OperandCheck.tokenAt]
  cases misplacedElement n <;>
    cases Initial.scan env.src n.span.start .normal env.kind.mode <;> rfl

theorem placement_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    placementIssue env ⟨n, path⟩ = placement env n path := by
  cases path with
  | nil => rfl
  | cons a outer =>
    simp only [placementIssue, placement, List.head?_cons, Option.map_some, Option.bind_some,
      Option.bind_eq_bind, scope_eq]
    cases scope a.parent.kind with
    | true => exact late n
    | false =>
      refine Eq.trans ?_ (early env n)
      cases misplacedElement n <;>
        cases Initial.scan env.src n.span.start .normal env.kind.mode <;> rfl

abbrev Namespace := Option (Alternative .namespace_check × Span)

def global (env : CheckEnv) (n parent : Node) : Namespace :=
  if parent.kind == .sourceFile then
    if env.externalModule then
      if env.kind.ambient then none else some (⟨"declaration", by decide⟩, n.span)
    else some (⟨"script", by decide⟩, n.span)
  else some (⟨"nested", by decide⟩, n.span)

def exported (n : Node) : Namespace :=
  if n.flags.ambient then none
  else if n.hasRole "moduleSpecifier" then none
  else (n.atRole "exportClause").bind fun clause =>
    if clause.kind == .namedExports then some (⟨"local_export", by decide⟩, n.span) else none

def external (n source : Node) : Namespace :=
  if source.kind == .stringLiteral then
    if n.kind == .exportDeclaration then some (⟨"reexport", by decide⟩, source.span)
    else some (⟨"external_import", by decide⟩, source.span)
  else none

def member (n : Node) : Namespace :=
  match n.externalSpecifier with
  | some source => external n source
  | none =>
    if n.kind == .exportDeclaration then exported n
    else if n.kind == .exportAssignment then
      if n.slotFlag 1 then some (⟨"assignment", by decide⟩, n.span)
      else some (⟨"default", by decide⟩, n.span)
    else none

def namespaceSteps (env : CheckEnv) (n : Node) : List Ancestor → Namespace
  | [] => none
  | a :: outer =>
    if n.kind == .namespaceExportDeclaration then global env n a.parent
    else if a.parent.kind == .moduleBlock then
      if Modifiers.namespaceOwner outer then member n else none
    else none

theorem specifier_kind {n source : Node} (some_ : n.externalSpecifier = some source) :
    n.kind = .importEqualsDeclaration ∨ n.kind = .importDeclaration ∨
      n.kind = .exportDeclaration := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr rfl)
    | cases some_

private def rest (n : Node) : Namespace := do
  if let some source := n.externalSpecifier then
    guard (source.kind == .stringLiteral)
    if n.kind == .exportDeclaration then return (⟨"reexport", by decide⟩, source.span)
    guard (n.kind == .importDeclaration || n.kind == .importEqualsDeclaration)
    return (⟨"external_import", by decide⟩, source.span)
  if n.kind == .exportDeclaration then
    guard (!n.flags.ambient && !n.hasRole "moduleSpecifier")
    guard ((n.atRole "exportClause").any (·.kind == .namedExports))
    return (⟨"local_export", by decide⟩, n.span)
  let .mk _ .exportAssignment (.optionalMany _ (.flag equals _)) _ := n | none
  if equals then return (⟨"assignment", by decide⟩, n.span)
  return (⟨"default", by decide⟩, n.span)

private theorem tail_eq (n : Node) : rest n = member n := by
  rw [rest]
  rw [member]
  cases got : n.externalSpecifier with
  | some source =>
    dsimp only
    rw [external]
    by_cases h : source.kind = .stringLiteral <;>
      rcases specifier_kind got with on | on | on <;> simp [guard, h, on]
  | none =>
    dsimp only
    clear got
    by_cases on : n.kind = .exportDeclaration
    · rw [exported]
      cases n.atRole "exportClause" with
      | none =>
        cases n.flags.ambient <;> cases n.hasRole "moduleSpecifier" <;> simp [guard, on]
      | some clause =>
        by_cases h : clause.kind = .namedExports <;>
          cases n.flags.ambient <;> cases n.hasRole "moduleSpecifier" <;> simp [guard, on, h]
    · obtain ⟨s, k, fs, flags⟩ := n
      change k ≠ .exportDeclaration at on
      cases k <;> first | contradiction | rfl | skip
      cases fs with
      | optionalMany _ rest =>
        cases rest with
        | flag b _ => cases b <;> rfl

theorem namespace_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    namespaceIssue env ⟨n, path⟩ = namespaceSteps env n path := by
  cases path with
  | nil => rfl
  | cons a outer =>
    rw [namespaceSteps]
    by_cases on : n.kind = .namespaceExportDeclaration
    · rw [global]
      rw [namespaceIssue]
      by_cases h : a.parent.kind = .sourceFile <;>
        cases env.externalModule <;> cases env.kind.ambient <;> simp [guard, on, h]
    · have shape : namespaceIssue env ⟨n, a :: outer⟩ = (do
          if n.kind == .namespaceExportDeclaration then
            if a.parent.kind != .sourceFile then return (⟨"nested", by decide⟩, n.span)
            if !env.externalModule then return (⟨"script", by decide⟩, n.span)
            guard (!env.kind.ambient)
            return (⟨"declaration", by decide⟩, n.span)
          guard (a.parent.kind == .moduleBlock)
          let owner := (← outer.head?).parent
          guard (owner.kind == .moduleDeclaration && !owner.ambientModule)
          rest n) := rfl
      rw [shape]
      simp only [beq_eq_false_iff_ne.mpr on, Option.bind_eq_bind]
      by_cases h : a.parent.kind = .moduleBlock
      · cases outer with
        | nil => simp only [h]; rfl
        | cons b rest =>
          rw [Modifiers.namespaceOwner]
          rcases Bool.eq_false_or_eq_true
            (b.parent.kind == .moduleDeclaration && !b.parent.ambientModule) with g | g
          · simp only [h, g, List.head?_cons, Option.bind_some]
            exact tail_eq n
          · simp only [h, g, List.head?_cons, Option.bind_some]
            rfl
      · simp only [beq_eq_false_iff_ne.mpr h]
        rfl

abbrev Argument := Option (Alternative .import_argument × Span)

def quoted (arg : Node) : Bool :=
  arg.kind == .literalType && (arg.atRole "literal").any (·.kind == .stringLiteral)

def typeArgument (n : Node) : Argument :=
  (n.atRole "argument").bind fun arg =>
    if quoted arg then none else some (⟨"type", by decide⟩, arg.span)

def arguments (n : Node) : Argument :=
  if (n.itemsAt "typeArguments").isSome then some (⟨"call_type", by decide⟩, n.span)
  else if (n.childrenAt "arguments").length = 0 ∨ 2 < (n.childrenAt "arguments").length then
    some (⟨"arity", by decide⟩, n.span)
  else ((n.childrenAt "arguments").find? (·.kind == .spreadElement)).map fun s =>
    (⟨"spread", by decide⟩, s.span)

def module (env : CheckEnv) (n : Node) (path : List Ancestor) : Argument :=
  n.externalSpecifier.bind fun source =>
    if source.kind == .stringLiteral then none
    else (path.head?.map Ancestor.parent).bind fun owner =>
      if scope owner.kind then
        (operandSpan env source).map fun s => (⟨"module", by decide⟩, s)
      else none

def argumentSteps (env : CheckEnv) (n : Node) (path : List Ancestor) : Argument :=
  if n.kind == .importType then typeArgument n
  else if n.kind == .callExpression then
    if (n.atRole "expression").any (importTarget env.src) then arguments n else none
  else module env n path

theorem argument_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    importArgumentIssue env ⟨n, path⟩ = argumentSteps env n path := by
  rw [argumentSteps]
  by_cases on : n.kind = .importType
  · rw [typeArgument]
    simp only [importArgumentIssue, on]
    cases n.atRole "argument" with
    | none => rfl
    | some arg =>
      rw [Option.bind_some, quoted]
      change (do
        guard (arg.kind != .literalType || !(arg.atRole "literal").any (·.kind == .stringLiteral))
        return (⟨"type", by decide⟩, arg.span) : Argument) = _
      by_cases h : arg.kind = .literalType <;>
        rcases Bool.eq_false_or_eq_true
          ((arg.atRole "literal").any (·.kind == .stringLiteral)) with g | g <;>
        simp [guard, h, g]
  by_cases call : n.kind = .callExpression
  · simp only [importArgumentIssue, call]
    cases (n.atRole "expression").any (importTarget env.src) with
    | false => rfl
    | true =>
      rw [arguments]
      cases n.itemsAt "typeArguments" with
      | some => rfl
      | none =>
        cases n.childrenAt "arguments" with
        | nil => rfl
        | cons a xs =>
          cases xs with
          | nil =>
            change ((List.find? _ [a]).bind _) = _
            cases List.find? (fun x => x.kind == Kind.spreadElement) [a] <;> rfl
          | cons b xs =>
            cases xs with
            | nil =>
              change ((List.find? _ [a, b]).bind _) = _
              cases List.find? (fun x => x.kind == Kind.spreadElement) [a, b] <;> rfl
            | cons c xs =>
              simp [guard]
  · simp only [importArgumentIssue, beq_eq_false_iff_ne.mpr on, beq_eq_false_iff_ne.mpr call,
      Option.bind_eq_bind]
    rw [module]
    cases n.externalSpecifier with
    | none => rfl
    | some source =>
      by_cases h : source.kind = .stringLiteral
      · simp [guard, h]
      cases path with
      | nil => simp [guard]
      | cons a outer =>
        simp only [Option.bind_some, beq_eq_false_iff_ne.mpr h, bne, scope, List.contains_cons, List.contains_nil,
          Bool.or_false, List.head?_cons, Option.map_some]
        rcases Bool.eq_false_or_eq_true (a.parent.kind == .sourceFile ||
          (a.parent.kind == .moduleBlock || a.parent.kind == .moduleDeclaration)) with g | g
        · simp only [g]
          cases operandSpan env source <;> rfl
        · simp only [g]
          rfl

end Spec.TypeScript.Full.Modules
