import Spec.TypeScript.Full.CheckStrict
import Spec.TypeScript.Full.CheckOperandRun
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.StrictCheck

def reserved := strictChecks[0]'(by decide)
def contextual := strictChecks[1]'(by decide)
def restricted := strictChecks[2]'(by decide)
def withStatement := strictChecks[3]'(by decide)
def deleted := strictChecks[4]'(by decide)
def labelled := strictChecks[5]'(by decide)

def entries : RankedChecks :=
  [(reserved, 2), (contextual, 3), (restricted, 4), (withStatement, 5), (deleted, 6),
    (labelled, 7)]

theorem reserved_index : syntaxChecks[2]? = some reserved := by
  rw [← List.head?_drop]
  rfl

theorem contextual_index : syntaxChecks[3]? = some contextual := by
  rw [← List.head?_drop]
  rfl

theorem restricted_index : syntaxChecks[4]? = some restricted := by
  rw [← List.head?_drop]
  rfl

theorem with_index : syntaxChecks[5]? = some withStatement := by
  rw [← List.head?_drop]
  rfl

theorem deleted_index : syntaxChecks[6]? = some deleted := by
  rw [← List.head?_drop]
  rfl

theorem labelled_index : syntaxChecks[7]? = some labelled := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      reserved_index, contextual_index, restricted_index, with_index, deleted_index,
      labelled_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> intro env v issue <;> rfl

structure Result where
  reserved : Option Span
  contextual : Option Span
  restricted : Option Span
  withStatement : Option Span
  deleted : Option Span
  labelled : Option Span

def empty : Result := ⟨none, none, none, none, none, none⟩

def result (env : CheckEnv) (v : Visit) : Result :=
  ⟨StrictCheck.reserved.run env v, StrictCheck.contextual.run env v,
    StrictCheck.restricted.run env v, StrictCheck.withStatement.run env v,
    StrictCheck.deleted.run env v, StrictCheck.labelled.run env v⟩

def future (name : List Nat) : Bool := futureReservedWords.any (fun w => name == Initial.ascii w)

def limited (name : List Nat) : Bool :=
  name == Initial.ascii "eval" || name == Initial.ascii "arguments"

def awaits (env : CheckEnv) (v : Visit) (name : List Nat) : Bool :=
  name == Initial.ascii "await" &&
    (v.node.flags.awaitContext || (env.externalModule && v.topLevel))

def yields (n : Node) (name : List Nat) : Bool :=
  n.flags.yieldContext && name == Initial.ascii "yield"

def context (env : CheckEnv) (v : Visit) (name : List Nat) : Result :=
  if future name && v.strict env then {empty with reserved := some v.node.span}
  else if awaits env v name || yields v.node name then
    {empty with contextual := some v.node.span}
  else empty

def binding (p : Node) : Bool :=
  (p.kind == .variableDeclaration || p.kind == .bindingElement) ||
    ((p.kind == .parameter || (p.kind == .functionDeclaration || p.kind == .functionExpression)) &&
      !p.flags.ambient)

def bound (path : List Ancestor) : Bool :=
  match path.head? with
  | none => false
  | some a =>
    if a.role == "name" then binding a.parent
    else if a.role == "operand" then a.parent.writesOperand
    else if a.role == "left" then a.parent.isAssignment else false

def outside (path : List Ancestor) : Bool := !path.head?.any Ancestor.identifierName

def identifier (env : CheckEnv) (v : Visit) : Result :=
  match replayName env.src v.node.span.start v.node.span.stop with
  | none => empty
  | some name =>
    if limited name then
      if bound v.path && v.strict env then {empty with restricted := some v.node.span} else empty
    else if !v.node.flags.ambient && outside v.path then context env v name else empty

def declaration (k : Kind) : Bool :=
  [Kind.functionDeclaration, .classDeclaration, .interfaceDeclaration, .typeAliasDeclaration,
    .enumDeclaration, .moduleDeclaration, .importDeclaration, .importEqualsDeclaration,
    .exportDeclaration, .exportAssignment, .namespaceExportDeclaration, .variableStatement].contains k

def label (n : Node) : Result :=
  match n.atRole "statement" with
  | none => empty
  | some stmt =>
    if declaration stmt.kind then
      match n.atRole "label" with
      | none => empty
      | some key => {empty with labelled := some key.span}
    else empty

def operand (n : Node) : Result :=
  match n.atRole "expression" with
  | none => empty
  | some name =>
    if name.kind == .identifier then {empty with deleted := some name.span} else empty

def evaluate (env : CheckEnv) (v : Visit) : Result :=
  if v.node.kind == .identifier then identifier env v
  else if v.node.kind == .withStatement then
    if v.strict env then
      {empty with withStatement := OperandCheck.tokenAt env v.node.span.start} else empty
  else if v.node.kind == .deleteExpression then
    if v.strict env then operand v.node else empty
  else if v.node.kind == .labeledStatement then
    if v.strict env then label v.node else empty
  else empty

private theorem contextual_run (later : Bool) (env : CheckEnv) (v : Visit) :
    contextualName later env v =
      if v.node.kind == .identifier && (!v.node.flags.ambient && outside v.path) then
        (replayName env.src v.node.span.start v.node.span.stop).bind fun name =>
          if later then (context env v name).reserved else (context env v name).contextual
      else none := by
  have shape : contextualName later env v = (do
      guard (v.node.kind == .identifier && !v.node.flags.ambient && outside v.path)
      let name ← replayName env.src v.node.span.start v.node.span.stop
      if later then guard (future name && v.strict env)
      else guard (!(future name && v.strict env) && ((name == Initial.ascii "await" &&
        ((env.externalModule && v.topLevel) || v.node.flags.awaitContext)) ||
        (name == Initial.ascii "yield" && v.node.flags.yieldContext)))
      return v.node.span) := rfl
  rw [shape, Bool.and_assoc]
  cases v.node.kind == .identifier && (!v.node.flags.ambient && outside v.path) with
  | false => rfl
  | true =>
    cases replayName env.src v.node.span.start v.node.span.stop with
    | none => rfl
    | some name =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      rw [context, awaits, yields]
      cases future name && v.strict env <;> cases later <;>
        cases name == Initial.ascii "await" <;> cases name == Initial.ascii "yield" <;>
        cases v.node.flags.awaitContext <;> cases v.node.flags.yieldContext <;>
        cases env.externalModule && v.topLevel <;> rfl

private theorem limited_plain {name : List Nat} (h : limited name = true) (env : CheckEnv)
    (v : Visit) : context env v name = empty := by
  rw [limited, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with rfl | rfl <;> cases h : v.node.flags.yieldContext <;>
    simp only [context, awaits, yields, h] <;> rfl

private theorem roles (a : Ancestor) (x y z : Bool) :
    ((a.role == "name" && x) || (a.role == "operand" && y) || (a.role == "left" && z)) =
      if a.role == "name" then x else if a.role == "operand" then y
      else if a.role == "left" then z else false := by
  by_cases h : a.role = "name"
  · rw [h]
    cases x <;> rfl
  · by_cases g : a.role = "operand"
    · rw [g]
      cases y <;> rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr g]
      cases a.role == "left" <;> rfl

private theorem binding_eq (p : Node) : (match p.kind with
    | .variableDeclaration | .bindingElement => true
    | .parameter | .functionDeclaration | .functionExpression => !p.flags.ambient
    | _ => false) = binding p := by
  rw [binding]
  cases p.kind <;> rfl

private theorem restricted_run (env : CheckEnv) (v : Visit) :
    restrictedName env v =
      if v.node.kind == .identifier then
        (replayName env.src v.node.span.start v.node.span.stop).bind fun name =>
          if limited name then
            if bound v.path && v.strict env then some v.node.span else none
          else none
      else none := by
  rw [restrictedName, Node.identifierIs, Node.identifierIs]
  cases v.node.kind == .identifier with
  | false => rfl
  | true =>
    cases replayName env.src v.node.span.start v.node.span.stop with
    | none => rfl
    | some name =>
      change (do
        guard (limited name)
        let a ← v.path.head?
        let named := match a.parent.kind with
          | .variableDeclaration | .bindingElement => true
          | .parameter | .functionDeclaration | .functionExpression => !a.parent.flags.ambient
          | _ => false
        guard ((a.role == "name" && named) || (a.role == "operand" && a.parent.writesOperand) ||
          (a.role == "left" && a.parent.isAssignment))
        guard (v.strict env)
        return v.node.span : Option Span) = if limited name then _ else _
      cases limited name with
      | false => rfl
      | true =>
        rw [bound]
        cases v.path.head? with
        | none => rfl
        | some a =>
          change (do
            guard ((a.role == "name" && (match a.parent.kind with
                | .variableDeclaration | .bindingElement => true
                | .parameter | .functionDeclaration | .functionExpression => !a.parent.flags.ambient
                | _ => false)) || (a.role == "operand" && a.parent.writesOperand) ||
              (a.role == "left" && a.parent.isAssignment))
            guard (v.strict env)
            return v.node.span : Option Span) =
              if (if a.role == "name" then binding a.parent else if a.role == "operand" then
                a.parent.writesOperand else if a.role == "left" then a.parent.isAssignment
                else false) && v.strict env then some v.node.span else none
          rw [binding_eq, roles]
          generalize (if a.role == "name" then binding a.parent else if a.role == "operand" then
            a.parent.writesOperand else if a.role == "left" then a.parent.isAssignment
            else false) = on
          cases on <;> cases v.strict env <;> rfl

theorem result_eq (env : CheckEnv) (v : Visit) : result env v = evaluate env v := by
  have shape : result env v = ⟨contextualName true env v, contextualName false env v,
    restrictedName env v, withStatementIssue env v, deletedName env v, declarationLabel env v⟩ := rfl
  have first : withStatementIssue env v =
      if v.node.kind == .withStatement then
        if v.strict env then OperandCheck.tokenAt env v.node.span.start else none
      else none := by
    rw [withStatementIssue, OperandCheck.tokenAt]
    cases v.node.kind == .withStatement <;> cases v.strict env <;> rfl
  have second : deletedName env v =
      if v.node.kind == .deleteExpression then
        if v.strict env then (operand v.node).deleted else none
      else none := by
    rw [deletedName, operand]
    cases v.node.kind == .deleteExpression <;> cases v.strict env <;> try rfl
    cases v.node.atRole "expression" with
    | none => rfl
    | some name =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      cases name.kind == .identifier <;> rfl
  have third : declarationLabel env v =
      if v.node.kind == .labeledStatement then
        if v.strict env then (label v.node).labelled else none
      else none := by
    have eq : declarationLabel env v = (do
        guard (v.node.kind == .labeledStatement && v.strict env)
        let stmt ← v.node.atRole "statement"
        guard (declaration stmt.kind)
        return (← v.node.atRole "label").span) := rfl
    rw [eq, label]
    cases v.node.kind == .labeledStatement <;> cases v.strict env <;> try rfl
    cases v.node.atRole "statement" with
    | none => rfl
    | some stmt =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      cases declaration stmt.kind <;> try rfl
      cases v.node.atRole "label" <;> rfl
  rw [shape, contextual_run, contextual_run, restricted_run, first, second, third, evaluate]
  by_cases a : v.node.kind = .identifier
  · rw [identifier]
    simp only [a]
    cases replayName env.src v.node.span.start v.node.span.stop with
    | none => cases !v.node.flags.ambient && outside v.path <;> rfl
    | some name =>
      cases h : limited name with
      | true =>
        simp only [Option.bind_some, limited_plain h, h]
        cases !v.node.flags.ambient && outside v.path <;>
          cases bound v.path && v.strict env <;> rfl
      | false =>
        simp only [Option.bind_some, h]
        cases !v.node.flags.ambient && outside v.path <;> try rfl
        simp only [context]
        cases future name && v.strict env <;>
          cases awaits env v name || yields v.node name <;> rfl
  · simp only [beq_eq_false_iff_ne.mpr a]
    by_cases b : v.node.kind = .withStatement
    · simp only [b]
      cases v.strict env <;> rfl
    · simp only [beq_eq_false_iff_ne.mpr b]
      by_cases c : v.node.kind = .deleteExpression
      · simp only [c, operand]
        cases v.strict env <;> try rfl
        cases v.node.atRole "expression" with
        | none => rfl
        | some name =>
          dsimp only
          cases name.kind == .identifier <;> rfl
      · simp only [beq_eq_false_iff_ne.mpr c, label]
        cases v.node.kind == .labeledStatement <;> cases v.strict env <;> try rfl
        cases v.node.atRole "statement" with
        | none => rfl
        | some stmt =>
          dsimp only
          cases declaration stmt.kind <;> try rfl
          cases v.node.atRole "label" <;> rfl

end Spec.TypeScript.Full.StrictCheck
