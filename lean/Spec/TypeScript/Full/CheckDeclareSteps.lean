import Spec.TypeScript.Full.CheckModuleSteps
import Spec.TypeScript.Full.CheckMember

namespace Spec.TypeScript.Full.Declares

open OperandCheck (tokenAt)

def declared (xs : List Node) : Option Span :=
  (xs.find? (·.kind == .declareKeyword)).map Node.span

def exportedTypes (env : CheckEnv) (n : Node) : ClauseAnswer :=
  if n.slotFlag 1 then
    (n.atRole "exportClause").bind fun names =>
      ((names.childrenAt "elements").find? typeSpecifier).bind fun bad =>
        (tokenAt env bad.span.start).map fun s => (⟨"type_export", by decide⟩, s)
  else none

def aliased (n : Node) : ClauseAnswer :=
  match declared (n.childrenAt "modifiers") with
  | some s => some (⟨"declare", by decide⟩, s)
  | none =>
    if n.slotFlag 2 then
      if n.externalSpecifier.isNone then some (⟨"type_alias", by decide⟩, n.span) else none
    else none

def quotedName (n : Node) (path : List Ancestor) : ClauseAnswer :=
  ((path.drop 1).head?.map Ancestor.parent).bind fun decl =>
    if decl.hasRole "moduleSpecifier" then none
    else (n.atRole "propertyName").bind fun key =>
      if key.kind == .stringLiteral then some (⟨"string_export", by decide⟩, key.span) else none

def clause (env : CheckEnv) (n : Node) : ClauseAnswer :=
  if n.slotToken 1 == some .kwDefer then deferredClause n
  else if n.slotToken 1 == some .kwType then typedClause env n else none

inductive Shape
  | clause | import_ | alias_ | export_ | specifier | other

def shape : Kind → Shape
  | .importClause => .clause
  | .importDeclaration => .import_
  | .importEqualsDeclaration => .alias_
  | .exportDeclaration => .export_
  | .exportSpecifier => .specifier
  | _ => .other

def clauseSteps (env : CheckEnv) (n : Node) (path : List Ancestor) : ClauseAnswer :=
  match shape n.kind with
  | .clause => clause env n
  | .import_ => (declared (n.childrenAt "modifiers")).map fun s => (⟨"declare", by decide⟩, s)
  | .alias_ => aliased n
  | .export_ => exportedTypes env n
  | .specifier => quotedName n path
  | .other => none

theorem clause_steps (env : CheckEnv) (n : Node) (path : List Ancestor) :
    importClauseIssue env ⟨n, path⟩ = clauseSteps env n path := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  case importClause =>
    exact clause_eq env (.mk s .importClause fs flags) rfl
  case importDeclaration =>
    generalize hn : Node.mk s Kind.importDeclaration fs flags = n
    have on : n.kind = .importDeclaration := by rw [← hn]; rfl
    have shape : importClauseIssue env ⟨n, path⟩ = (do
        if let some d := (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) then
          return (⟨"declare", by decide⟩, d.span)
        none) := by
      rw [← hn]
      rfl
    rw [shape, clauseSteps, on]
    change _ = (declared (n.childrenAt "modifiers")).map _
    rw [declared]
    cases (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) <;> rfl
  case importEqualsDeclaration =>
    cases fs with
    | optionalMany mods rest =>
      cases rest with
      | child key rest =>
        cases rest with
        | flag b rest =>
          generalize hn : Node.mk s Kind.importEqualsDeclaration
            (.optionalMany mods (.child key (.flag b rest))) flags = n
          have flag : n.slotFlag 2 = b := by rw [← hn]; rfl
          have on : n.kind = .importEqualsDeclaration := by rw [← hn]; rfl
          have shape : importClauseIssue env ⟨n, path⟩ = (do
              if let some d := (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) then
                return (⟨"declare", by decide⟩, d.span)
              if b then
                guard n.externalSpecifier.isNone
                return (⟨"type_alias", by decide⟩, n.span)
              none) := by
            rw [← hn]
            cases b <;> rfl
          rw [shape, clauseSteps, on]
          change _ = aliased n
          rw [aliased, declared, flag]
          cases (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) <;> cases b <;>
            cases n.externalSpecifier <;> rfl
  case exportDeclaration =>
    generalize hn : Node.mk s Kind.exportDeclaration fs flags = n
    have on : n.kind = .exportDeclaration := by rw [← hn]; rfl
    have shape : importClauseIssue env ⟨n, path⟩ = (do
        if n.typeOnlyModule then
          let names ← n.atRole "exportClause"
          let bad ← (names.childrenAt "elements").find? typeSpecifier
          return (⟨"type_export", by decide⟩, ← env.firstToken bad)
        none) := by
      rw [← hn]
      rfl
    rw [shape, clauseSteps, on, type_module_eq n on]
    change _ = exportedTypes env n
    rw [exportedTypes]
    cases n.slotFlag 1 with
    | false => rfl
    | true =>
      cases n.atRole "exportClause" with
      | none => rfl
      | some names =>
        simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some, Modules.token_eq]
        cases (names.childrenAt "elements").find? typeSpecifier with
        | none => rfl
        | some bad =>
          rw [Option.bind_some, Option.bind_some]
          cases tokenAt env bad.span.start <;> rfl
  case exportSpecifier =>
    generalize hn : Node.mk s Kind.exportSpecifier fs flags = n
    have on : n.kind = .exportSpecifier := by rw [← hn]; rfl
    cases path with
    | nil => rw [← hn]; rfl
    | cons a path =>
      cases path with
      | nil => rw [← hn]; rfl
      | cons decl path =>
        have shape : importClauseIssue env ⟨n, a :: decl :: path⟩ = (do
            guard (!decl.parent.hasRole "moduleSpecifier")
            let key ← n.atRole "propertyName"
            guard (key.kind == .stringLiteral)
            return (⟨"string_export", by decide⟩, key.span)) := by
          rw [← hn]
          rfl
        rw [shape, clauseSteps, on]
        change _ = quotedName n (a :: decl :: path)
        rw [quotedName]
        simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.map_some,
          Option.bind_some]
        cases decl.parent.hasRole "moduleSpecifier" with
        | true => rfl
        | false =>
          cases n.atRole "propertyName" with
          | none => rfl
          | some key =>
            by_cases text : key.kind = .stringLiteral <;> simp [guard, text]

abbrev MemberAnswer := Option (Alternative .member_modifier × Span)

def constant (env : CheckEnv) (owner : Node) : Option Span :=
  match owner.atRole "name" with
  | some key => some key.span
  | none =>
    if owner.kind == .«constructor» then
      (owner.itemsAt "modifiers").bind fun mods =>
        (tokenAt env mods.span.stop).map fun s => ⟨owner.span.start, s.stop⟩
    else none

theorem constant_eq (env : CheckEnv) (owner : Node) :
    constantSpan env owner = constant env owner := by
  rw [constantSpan, constant]
  cases owner.atRole "name" with
  | some => rfl
  | none =>
    cases owner.kind == .«constructor» with
    | false => rfl
    | true =>
      cases owner.itemsAt "modifiers" with
      | none => rfl
      | some mods =>
        simp only [tokenAt, Option.bind_some, ↓reduceIte]
        change (do
          let .ok t := Initial.scan env.src mods.span.stop .normal env.kind.mode | none
          return (⟨owner.span.start, t.span.stop⟩ : Span)) = _
        cases Initial.scan env.src mods.span.stop .normal env.kind.mode <;> rfl

def separate (k : Kind) : Bool := [Kind.typeParameter, .indexSignature,
  .classStaticBlockDeclaration, .propertyAssignment, .shorthandPropertyAssignment,
  .namespaceExportDeclaration].contains k

def typeMember (k : Kind) : Bool := k == .propertySignature || k == .methodSignature

def immutable (k : Kind) : Bool :=
  k == .propertyDeclaration || (k == .propertySignature || k == .parameter)

def abstractable (k : Kind) : Bool := [Kind.classDeclaration, .constructorType,
  .methodDeclaration, .propertyDeclaration, .getAccessor, .setAccessor].contains k

def moduleScope (k : Kind) : Bool := k == .sourceFile || k == .moduleBlock

def placed (env : CheckEnv) (m owner : Node) (outer : Kind) : MemberAnswer :=
  match m.kind with
  | .constKeyword =>
    if outer.classLike then (constant env owner).map fun s => (⟨"constant", by decide⟩, s)
    else none
  | .readonlyKeyword =>
    if immutable owner.kind then none else some (⟨"readonly", by decide⟩, m.span)
  | .accessorKeyword =>
    if owner.kind == .propertyDeclaration then none else some (⟨"accessor", by decide⟩, m.span)
  | .abstractKeyword =>
    if abstractable owner.kind then none else some (⟨"abstract", by decide⟩, m.span)
  | .exportKeyword => if outer.classLike then some (⟨"class_member", by decide⟩, m.span) else none
  | .declareKeyword =>
    if outer.classLike then
      if owner.kind == .propertyDeclaration then none
      else some (⟨"class_member", by decide⟩, m.span)
    else none
  | .staticKeyword | .publicKeyword | .privateKeyword | .protectedKeyword =>
    if moduleScope outer then some (⟨"module_member", by decide⟩, m.span) else none
  | _ => none

def member (env : CheckEnv) (m owner : Node) (outer : Kind) : MemberAnswer :=
  if m.kind == .decorator then none
  else if separate owner.kind then none
  else if typeMember owner.kind && !(m.kind == .readonlyKeyword) then
    some (⟨"type_member", by decide⟩, m.span)
  else placed env m owner outer

def memberSteps (env : CheckEnv) (m : Node) : List Ancestor → MemberAnswer
  | a :: b :: _ => if a.role == "modifiers" then member env m a.parent b.parent.kind else none
  | _ => none

private def rest (env : CheckEnv) (m owner : Node) (parent : Kind) : MemberAnswer :=
  let k := owner.kind
  match m.kind with
  | .constKeyword => do
    guard parent.classLike
    return (⟨"constant", by decide⟩, ← constantSpan env owner)
  | .readonlyKeyword => do
    guard (k != .propertyDeclaration && k != .propertySignature && k != .parameter)
    return (⟨"readonly", by decide⟩, m.span)
  | .accessorKeyword => do
    guard (k != .propertyDeclaration)
    return (⟨"accessor", by decide⟩, m.span)
  | .abstractKeyword => do
    guard (![Kind.classDeclaration, .constructorType, .methodDeclaration,
      .propertyDeclaration, .getAccessor, .setAccessor].contains k)
    return (⟨"abstract", by decide⟩, m.span)
  | .exportKeyword | .declareKeyword => do
    guard (parent.classLike && (m.kind == .exportKeyword || k != .propertyDeclaration))
    return (⟨"class_member", by decide⟩, m.span)
  | .staticKeyword | .publicKeyword | .privateKeyword | .protectedKeyword => do
    guard (parent == .sourceFile || parent == .moduleBlock)
    return (⟨"module_member", by decide⟩, m.span)
  | _ => none

private theorem unless_ {α : Type} (b : Bool) (x : α) :
    (do guard (!b); return x : Option α) = if b then none else some x := by
  cases b <;> rfl

private theorem when_ {α : Type} (b : Bool) (x : α) :
    (do guard b; return x : Option α) = if b then some x else none := by
  cases b <;> rfl

private theorem rest_eq (env : CheckEnv) (m owner : Node) (outer : Kind) :
    rest env m owner outer = placed env m owner outer := by
  obtain ⟨s, k, fs, flags⟩ := m
  cases k <;> try rfl
  case constKeyword =>
    change (do guard outer.classLike; return (⟨"constant", by decide⟩, ← constantSpan env owner) :
      MemberAnswer) = if outer.classLike then
        (constant env owner).map fun s => (⟨"constant", by decide⟩, s) else none
    rw [constant_eq]
    cases outer.classLike <;> cases constant env owner <;> rfl
  case readonlyKeyword =>
    have flat : (owner.kind != .propertyDeclaration && owner.kind != .propertySignature &&
        owner.kind != .parameter) = !immutable owner.kind := by
      rw [immutable, Bool.not_or, Bool.not_or, Bool.and_assoc]
      rfl
    change (do
      guard (owner.kind != .propertyDeclaration && owner.kind != .propertySignature &&
        owner.kind != .parameter)
      return (⟨"readonly", by decide⟩, s) : MemberAnswer) = _
    rw [flat]
    exact unless_ _ _
  case accessorKeyword => exact unless_ _ _
  case abstractKeyword => exact unless_ _ _
  case exportKeyword =>
    change (do guard (outer.classLike && true); return (⟨"class_member", by decide⟩, s) :
      MemberAnswer) = if outer.classLike then some (⟨"class_member", by decide⟩, s) else none
    cases outer.classLike <;> rfl
  case declareKeyword =>
    change (do
      guard (outer.classLike && (false || !(owner.kind == .propertyDeclaration)))
      return (⟨"class_member", by decide⟩, s) : MemberAnswer) = if outer.classLike then
        if owner.kind == .propertyDeclaration then none
        else some (⟨"class_member", by decide⟩, s) else none
    cases outer.classLike with
    | false => rfl
    | true => exact unless_ _ _
  all_goals exact when_ _ _

theorem member_eq (env : CheckEnv) (m : Node) (path : List Ancestor) :
    memberModifierIssue env ⟨m, path⟩ = memberSteps env m path := by
  cases path with
  | nil => rfl
  | cons a path =>
    cases path with
    | nil => rfl
    | cons b path =>
      have shape : memberModifierIssue env ⟨m, a :: b :: path⟩ = (do
          guard (a.role == "modifiers" && m.kind != .decorator)
          guard (!separate a.parent.kind)
          if typeMember a.parent.kind && m.kind != .readonlyKeyword then
            return (⟨"type_member", by decide⟩, m.span)
          rest env m a.parent b.parent.kind) := rfl
      rw [shape, rest_eq, memberSteps, member, bne, bne]
      cases a.role == "modifiers" with
      | false => rfl
      | true =>
        by_cases on : m.kind = .decorator
        · simp [guard, on]
        · simp only [beq_eq_false_iff_ne.mpr on]
          cases separate a.parent.kind with
          | true => rfl
          | false =>
            cases typeMember a.parent.kind && !(m.kind == .readonlyKeyword) <;> rfl

abbrev Ambient := Option (Alternative .ambient_check × Span)

def bare (s : Modifiers.Seen) : Bool := !(s.declared || (s.exported || s.defaulted))

def declaration (k : Kind) : Bool := [Kind.classDeclaration, .functionDeclaration,
  .enumDeclaration, .moduleDeclaration, .variableStatement].contains k

theorem needs_eq (n : Node) : needsDeclare n =
    (declaration n.kind && bare (Modifiers.collect (n.childrenAt "modifiers"))) := by
  rw [bare, ← Bool.or_assoc]
  rfl

def root (env : CheckEnv) (n : Node) : Ambient :=
  if env.kind.ambient then
    ((n.childrenAt "statements").find? needsDeclare).bind fun d =>
      (tokenAt env d.span.start).map fun s => (⟨"declare", by decide⟩, s)
  else none

def redundant (n parent : Node) : Option Span :=
  if parent.kind == .moduleBlock then
    if parent.flags.ambient then declared (n.childrenAt "modifiers") else none
  else none

def statement (env : CheckEnv) (n parent : Node) : Ambient :=
  ((parent.childrenAt "statements").find? (fun s => executableStatement s.kind)).bind fun first =>
    if first.span == n.span then
      (tokenAt env n.span.start).map fun s => (⟨"statement", by decide⟩, s)
    else none

def exported (env : CheckEnv) (n : Node) : Ambient :=
  (n.atRole "expression").bind fun e =>
    if e.entityNameExpression then none
    else (operandSpan env e).map fun s => (⟨"assignment", by decide⟩, s)

def reported (env : CheckEnv) (n init : Node) (fixed : Bool) : Ambient :=
  if fixed && !n.hasRole "type" then
    if ambientLiteral init || possibleEnum init then none
    else (operandSpan env init).map fun s => (⟨"constant", by decide⟩, s)
  else (operandSpan env init).map fun s => (⟨"initializer", by decide⟩, s)

def initial (env : CheckEnv) (n : Node) (path : List Ancestor) : Ambient :=
  if n.kind == .variableDeclaration || n.kind == .propertyDeclaration then
    (n.atRole "initializer").bind fun init =>
      (path.head?.map Ancestor.parent).bind fun owner =>
        ((path.drop 1).head?.map Ancestor.parent).bind fun holder =>
          if n.kind == .variableDeclaration && holder.kind.iterationBinding then none
          else reported env n init (n.hasModifier .readonlyKeyword ||
            owner.flags.declarationKind == some .const)
  else none

def container (k : Kind) : Bool := [Kind.sourceFile, .moduleBlock, .block].contains k

def place (env : CheckEnv) (n : Node) (a : Ancestor) (outer : List Ancestor) : Ambient :=
  if n.kind == .block && (a.parent.kind.callable && a.role == "body") then
    (tokenAt env n.span.start).map fun s => (⟨"implementation", by decide⟩, s)
  else if a.role == "statements" && (executableStatement n.kind && container a.parent.kind) then
    statement env n a.parent
  else if n.kind == .exportAssignment then exported env n
  else initial env n (a :: outer)

def inside (env : CheckEnv) (n : Node) : List Ancestor → Ambient
  | [] => none
  | a :: outer =>
    match redundant n a.parent with
    | some s => some (⟨"redundant", by decide⟩, s)
    | none => place env n a outer

def ambientSteps (env : CheckEnv) (n : Node) (path : List Ancestor) : Ambient :=
  if n.kind == .sourceFile then root env n
  else if n.flags.ambient then inside env n path
  else none

private theorem initial_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    ambientInitialValue env ⟨n, path⟩ = initial env n path := by
  rw [ambientInitialValue, initial]
  dsimp only
  cases n.kind == .variableDeclaration || n.kind == .propertyDeclaration with
  | false => rfl
  | true =>
    cases n.atRole "initializer" with
    | none => rfl
    | some init =>
      cases path with
      | nil => rfl
      | cons a path =>
        cases path with
        | nil => rfl
        | cons b path =>
          simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.map_some,
            Option.bind_some, ↓reduceIte]
          cases n.kind == .variableDeclaration && b.parent.kind.iterationBinding with
          | true => rfl
          | false =>
            rw [reported]
            change (do
              if (n.hasModifier .readonlyKeyword ||
                  a.parent.flags.declarationKind == some .const) && !n.hasRole "type" then
                guard (!ambientLiteral init && !possibleEnum init)
                return (⟨"constant", by decide⟩, ← operandSpan env init)
              return (⟨"initializer", by decide⟩, ← operandSpan env init) : Ambient) = _
            cases (n.hasModifier .readonlyKeyword ||
              a.parent.flags.declarationKind == some .const) && !n.hasRole "type" <;>
              cases ambientLiteral init <;> cases possibleEnum init <;>
              cases operandSpan env init <;> rfl

private theorem root_eq (env : CheckEnv) (n : Node) (path : List Ancestor)
    (on : n.kind = .sourceFile) : ambientIssue env ⟨n, path⟩ = root env n := by
  rw [root]
  have shape : ambientIssue env ⟨n, path⟩ = (do
      if n.kind == .sourceFile then
        guard env.kind.ambient
        let decl ← (n.childrenAt "statements").find? needsDeclare
        return (⟨"declare", by decide⟩, ← env.firstToken decl)
      ambientIssue env ⟨n, path⟩) := by
    rw [ambientIssue, on]
    rfl
  rw [shape, on]
  cases env.kind.ambient with
  | false => rfl
  | true =>
    cases (n.childrenAt "statements").find? needsDeclare with
    | none => rfl
    | some d =>
      change (env.firstToken d).bind _ = (tokenAt env d.span.start).map _
      rw [Modules.token_eq]
      cases tokenAt env d.span.start <;> rfl

private def later (env : CheckEnv) (n : Node) (a : Ancestor) (outer : List Ancestor) :
    Ambient := do
  if n.kind == .block && a.parent.kind.callable && a.role == "body" then
    return (⟨"implementation", by decide⟩, ← env.firstToken n)
  if a.role == "statements" && executableStatement n.kind && container a.parent.kind then
    let first ← (a.parent.childrenAt "statements").find? (fun s => executableStatement s.kind)
    guard (first.span == n.span)
    return (⟨"statement", by decide⟩, ← env.firstToken n)
  if n.kind == .exportAssignment then
    let e ← n.atRole "expression"
    guard (!e.entityNameExpression)
    return (⟨"assignment", by decide⟩, ← operandSpan env e)
  ambientInitialValue env ⟨n, a :: outer⟩

private theorem later_eq (env : CheckEnv) (n : Node) (a : Ancestor) (outer : List Ancestor) :
    later env n a outer = place env n a outer := by
  rw [later, place, initial_eq, Bool.and_assoc, Bool.and_assoc, Modules.token_eq]
  cases n.kind == .block && (a.parent.kind.callable && a.role == "body") with
  | true => cases tokenAt env n.span.start <;> rfl
  | false =>
    cases a.role == "statements" && (executableStatement n.kind && container a.parent.kind) with
    | true =>
      rw [statement]
      cases (a.parent.childrenAt "statements").find? (fun s => executableStatement s.kind) with
      | none => rfl
      | some first =>
        change (do
          guard (first.span == n.span)
          return (⟨"statement", by decide⟩, ← tokenAt env n.span.start) : Ambient) =
          if first.span == n.span then _ else none
        cases first.span == n.span <;> cases tokenAt env n.span.start <;> rfl
    | false =>
      cases n.kind == .exportAssignment with
      | false => rfl
      | true =>
        rw [exported]
        cases n.atRole "expression" with
        | none => rfl
        | some e =>
          change (do
            guard (!e.entityNameExpression)
            return (⟨"assignment", by decide⟩, ← operandSpan env e) : Ambient) =
            if e.entityNameExpression then none else _
          cases e.entityNameExpression <;> cases operandSpan env e <;> rfl

theorem ambient_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    ambientIssue env ⟨n, path⟩ = ambientSteps env n path := by
  rw [ambientSteps]
  by_cases on : n.kind = .sourceFile
  · rw [root_eq env n path on, beq_iff_eq.mpr on]
    rfl
  rw [beq_eq_false_iff_ne.mpr on]
  cases path with
  | nil =>
    simp only [ambientIssue, beq_eq_false_iff_ne.mpr on]
    cases n.flags.ambient <;> rfl
  | cons a outer =>
    have shape : ambientIssue env ⟨n, a :: outer⟩ = (do
        if n.kind == .sourceFile then
          guard env.kind.ambient
          let decl ← (n.childrenAt "statements").find? needsDeclare
          return (⟨"declare", by decide⟩, ← env.firstToken decl)
        guard n.flags.ambient
        if a.parent.kind == .moduleBlock && a.parent.flags.ambient then
          if let some m := (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) then
            return (⟨"redundant", by decide⟩, m.span)
        later env n a outer) := rfl
    rw [shape, beq_eq_false_iff_ne.mpr on, inside, redundant, declared, later_eq]
    cases n.flags.ambient <;> cases a.parent.kind == .moduleBlock <;>
      cases a.parent.flags.ambient <;>
      cases (n.childrenAt "modifiers").find? (·.kind == .declareKeyword) <;> rfl

theorem literal_eq (n : Node) : ambientLiteral n =
    (n.magnitude.any Kind.numeric || ((n.kind == .trueKeyword || n.kind == .falseKeyword) ||
      (n.kind == .stringLiteral || n.kind == .noSubstitutionTemplateLiteral))) := by
  rw [ambientLiteral, ambient_number_eq]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_assoc]

end Spec.TypeScript.Full.Declares
