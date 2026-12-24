import Spec.TypeScript.Full.CheckVariableRun

namespace Spec.TypeScript.Full.VariableCheck

structure Binding where
  missing : Option Span
  destructuring : Option Span
  resource : Option Span
  initializer : Option Span
  untyped : Option Span
  context : Option Span
  named : Option Span

def bindingRuns (env : CheckEnv) (v : Visit) : Binding :=
  ⟨VariableCheck.missing.run env v, VariableCheck.destructuring.run env v,
    resourcePattern.run env v, definiteInitializer.run env v, definiteType.run env v,
    definiteContext.run env v, VariableCheck.named.run env v⟩

def nothing : Binding := ⟨none, none, none, none, none, none, none⟩

inductive BindingFault where
  | missing | destructuring | resource | initializer | untyped | context

def report (span : Span) : BindingFault → Binding
  | .missing => {nothing with missing := some span}
  | .destructuring => {nothing with destructuring := some span}
  | .resource => {nothing with resource := some span}
  | .initializer => {nothing with initializer := some span}
  | .untyped => {nothing with untyped := some span}
  | .context => {nothing with context := some span}

structure Site where
  kind : DeclarationKind
  ambient : Bool
  iterates : Bool
  direct : Bool

def site (n : Node) (path : List Ancestor) : Option Site :=
  match path.head?.map Ancestor.parent, path[1]?.map Ancestor.parent with
  | some owner, some outer =>
    if owner.kind == .variableDeclarationList then
      owner.flags.declarationKind.map fun kind =>
        ⟨kind, n.flags.ambient || owner.flags.ambient, outer.kind.iterationBinding,
          outer.kind == .variableStatement⟩
    else none
  | _, _ => none

def keyed (place : Site) (key : Kind) (initialized : Bool) : Option BindingFault :=
  if key.bindingPattern && place.kind.resource then some .resource
  else if initialized then none
  else if place.iterates || place.ambient then none
  else if key.bindingPattern then some .destructuring
  else if place.kind == .const || place.kind.resource then some .missing
  else none

def definite (place : Site) (initialized typed : Bool) : Option BindingFault :=
  if initialized then some .initializer
  else if !typed then some .untyped
  else if place.ambient || !place.direct then some .context
  else none

def asserted (n : Node) (place : Site) (initialized : Bool) : Option (BindingFault × Span) :=
  (n.atRole "exclamationToken").bind fun bang =>
    (definite place initialized (n.hasRole "type")).map fun fault => (fault, bang.span)

def issue (n : Node) (path : List Ancestor) : Option (BindingFault × Span) :=
  (site n path).bind fun place =>
    (n.atRole "name").bind fun key =>
      match keyed place key.kind (n.hasRole "initializer") with
      | some fault => some (fault, key.span)
      | none => asserted n place (n.hasRole "initializer")

def letName (env : CheckEnv) (v : Visit) : Option Span :=
  if v.node.identifierIs env.src "let" &&
      (variableOwner v.path).any (fun kind => !(kind == .var)) then some v.node.span
  else none

def binding (env : CheckEnv) (v : Visit) : Binding :=
  if v.node.kind == .variableDeclaration then
    match issue v.node v.path with
    | some (fault, span) => report span fault
    | none => nothing
  else {nothing with named := letName env v}

private def key : BindingFault → Alternative .variable_binding
  | .missing => ⟨"missing_initializer", by decide⟩
  | .destructuring => ⟨"destructuring", by decide⟩
  | .resource => ⟨"resource_pattern", by decide⟩
  | .initializer => ⟨"definite_initializer", by decide⟩
  | .untyped => ⟨"definite_type", by decide⟩
  | .context => ⟨"definite_context", by decide⟩

private def marked (ambient initialized untyped direct : Bool) (span : Span) :
    Option (Alternative .variable_binding × Span) := do
  if initialized then return (⟨"definite_initializer", by decide⟩, span)
  if untyped then return (⟨"definite_type", by decide⟩, span)
  guard (ambient || !direct)
  return (⟨"definite_context", by decide⟩, span)

private def settled (kind : DeclarationKind) (pattern : Bool) (span : Span)
    (ambient initialized untyped iterates direct : Bool) (bang : Option Node) :
    Option (Alternative .variable_binding × Span) := do
  if pattern && kind.resource then return (⟨"resource_pattern", by decide⟩, span)
  if !iterates && !ambient && !initialized then
    if pattern then return (⟨"destructuring", by decide⟩, span)
    if kind == .const || kind.resource then return (⟨"missing_initializer", by decide⟩, span)
  let bang ← bang
  marked ambient initialized untyped direct bang.span

private def decided (on owned : Bool) (kind : Option DeclarationKind) (name : Option Node)
    (ambient initialized untyped iterates direct : Bool) (bang : Option Node) :
    Option (Alternative .variable_binding × Span) := do
  guard on
  guard owned
  let kind ← kind
  let name ← name
  settled kind name.kind.bindingPattern name.span ambient initialized untyped iterates direct bang

private theorem pair_eq (n : Node) (a b : Ancestor) (rest : List Ancestor) :
    variableIssue ⟨n, a :: b :: rest⟩ =
      decided (n.kind == .variableDeclaration) (a.parent.kind == .variableDeclarationList)
        a.parent.flags.declarationKind (n.atRole "name")
        (n.flags.ambient || a.parent.flags.ambient) (n.atRole "initializer").isSome
        (n.atRole "type").isNone b.parent.kind.iterationBinding
        (b.parent.kind == .variableStatement) (n.atRole "exclamationToken") := rfl

private theorem issue_eq (n : Node) (path : List Ancestor) (on : n.kind = .variableDeclaration) :
    variableIssue ⟨n, path⟩ = (issue n path).map fun x => (key x.1, x.2) := by
  rcases path with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · unfold variableIssue
    simp only [on]
    rfl
  · unfold variableIssue
    simp only [on]
    rfl
  · rw [pair_eq, ← Option.not_isSome, on]
    unfold issue asserted site
    simp only [List.head?_cons, Option.map_some, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Node.hasRole]
    generalize (n.flags.ambient || a.parent.flags.ambient) = ambient
    generalize (n.atRole "initializer").isSome = initialized
    generalize (n.atRole "type").isSome = typed
    generalize b.parent.kind.iterationBinding = iterates
    generalize (b.parent.kind == .variableStatement) = direct
    generalize (a.parent.kind == .variableDeclarationList) = owned
    generalize n.atRole "exclamationToken" = bang
    generalize a.parent.flags.declarationKind = kind
    cases n.atRole "name" with
    | none => cases owned <;> cases kind <;> rfl
    | some name =>
      cases owned with
      | false => cases kind <;> rfl
      | true =>
        rcases kind with _ | kind
        · rfl
        · change settled kind name.kind.bindingPattern name.span ambient initialized (!typed)
            iterates direct bang = _
          simp only [↓reduceIte, Option.map_some, Option.bind_some]
          generalize name.span = span
          generalize name.kind = shape
          unfold keyed
          generalize shape.bindingPattern = pattern
          rcases bang with _ | bang <;> cases kind <;> cases pattern <;> cases ambient <;>
            cases initialized <;> cases typed <;> cases iterates <;> cases direct <;> rfl

private def select (wanted : Alternative .variable_binding)
    (found : Option (Alternative .variable_binding × Span)) : Option Span := do
  let (key, span) ← found
  guard (key == wanted)
  return span

private theorem let_eq (env : CheckEnv) (v : Visit) :
    VariableCheck.named.run env v = letName env v := by
  change (do
    guard (v.node.identifierIs env.src "let")
    let kind ← variableOwner v.path
    guard (kind != DeclarationKind.var)
    return v.node.span) = _
  unfold letName
  cases v.node.identifierIs env.src "let" with
  | false => rfl
  | true =>
    cases variableOwner v.path with
    | none => rfl
    | some kind => cases kind <;> rfl

private theorem wrong (n : Node) (path : List Ancestor) (off : n.kind ≠ .variableDeclaration) :
    variableIssue ⟨n, path⟩ = none := by
  unfold variableIssue
  simp only [beq_eq_false_iff_ne.mpr off]
  rfl

private theorem unnamed (n : Node) (path : List Ancestor) (env : CheckEnv)
    (on : n.kind = .variableDeclaration) : letName env ⟨n, path⟩ = none := by
  unfold letName Node.identifierIs
  simp only [on, show (Kind.variableDeclaration == Kind.identifier) = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem binding_eq (env : CheckEnv) (v : Visit) : bindingRuns env v = binding env v := by
  have runs : bindingRuns env v =
      ⟨select (key .missing) (variableIssue v), select (key .destructuring) (variableIssue v),
        select (key .resource) (variableIssue v), select (key .initializer) (variableIssue v),
        select (key .untyped) (variableIssue v), select (key .context) (variableIssue v),
        VariableCheck.named.run env v⟩ := rfl
  obtain ⟨n, path⟩ := v
  rw [runs, let_eq, binding]
  dsimp only
  by_cases on : n.kind = .variableDeclaration
  · rw [issue_eq n path on, unnamed n path env on, on]
    rcases issue n path with _ | ⟨fault, span⟩
    · rfl
    · cases fault <;> rfl
  · rw [wrong n path on, beq_eq_false_iff_ne.mpr on]
    rfl

inductive Hop where
  | climb | declared | stop

def hop (inner outer : Kind) : Hop :=
  if inner == .bindingElement && outer.bindingPattern then .climb
  else if inner == .variableDeclaration && outer == .variableDeclarationList then .declared
  else .stop

theorem owner_step (a b : Ancestor) (rest : List Ancestor) :
    variableOwner (a :: b :: rest) =
      if a.role == "name" then
        match hop a.parent.kind b.parent.kind with
        | .climb => variableOwner rest
        | .declared => b.parent.flags.declarationKind
        | .stop => none
      else none := by
  rw [variableOwner]
  unfold hop
  by_cases r : a.role = "name"
  · simp only [r, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases a.parent.kind == .bindingElement && b.parent.kind.bindingPattern <;>
      cases a.parent.kind == .variableDeclaration && b.parent.kind == .variableDeclarationList <;> rfl
  · simp only [bne_iff_ne.mpr r, beq_eq_false_iff_ne.mpr r, Bool.false_eq_true, ↓reduceIte]

end Spec.TypeScript.Full.VariableCheck
