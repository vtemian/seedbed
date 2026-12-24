import Spec.TypeScript.Full.CheckResourceRank
import Spec.TypeScript.Full.CheckLoopAwait

namespace Spec.TypeScript.Full.ResourceCheck

structure Result where
  unblocked : Option Span
  modifiers : Option Span
  awaiting : Option Span
  inStatic : Option Span

def empty : Result := ⟨none, none, none, none⟩

def result (env : CheckEnv) (v : Visit) : Result :=
  ⟨blockless.run env v, modified.run env v, ResourceCheck.awaiting.run env v,
    staticUsing.run env v⟩

def lexical : Option DeclarationKind → Bool
  | some kind => kind != .var
  | none => false

def resource : Option DeclarationKind → Bool
  | some kind => kind.resource
  | none => false

def body (k : Kind) : Bool := k.iteration || k == .ifStatement || k == .withStatement

def single : List Ancestor → Bool
  | [] => false
  | a :: rest => if a.parent.kind == .labeledStatement then single rest else body a.parent.kind

def forbidden (k : Kind) : Bool :=
  k == .exportKeyword || k == .defaultKeyword || k == .declareKeyword

def modifier (xs : List Node) : Option Span := (xs.find? fun m => forbidden m.kind).map (·.span)

def declared (n : Node) (path : List Ancestor) : Result :=
  match n.atRole "declarationList" with
  | none => empty
  | some xs => {empty with
      unblocked := if lexical xs.flags.declarationKind && single path then some n.span else none
      modifiers := if resource xs.flags.declarationKind then modifier (n.childrenAt "modifiers")
        else none}

def clause (path : List Ancestor) : Bool :=
  (path[1]?.map Ancestor.parent).any fun n => n.kind == .caseClause || n.kind == .defaultClause

def placed (path : List Ancestor) : Bool :=
  match path.head?.map Ancestor.parent with
  | none => false
  | some owner =>
    if owner.kind == .forInStatement then false
    else !(owner.kind == .variableStatement && clause path)

def waits (n : Node) : Bool := n.flags.declarationKind == some .awaitUsing

def waiting (env : CheckEnv) (v : Visit) : Result :=
  if waits v.node && !v.node.flags.ambient && placed v.path then
    if LoopCheck.inside v.path then {empty with inStatic := some v.node.span}
    else if LoopCheck.restricted env v then
      {empty with awaiting := OperandCheck.tokenAt env v.node.span.start}
    else empty
  else empty

def evaluate (env : CheckEnv) (v : Visit) : Result :=
  if v.node.kind == .variableStatement then declared v.node v.path
  else if v.node.kind == .variableDeclarationList then waiting env v
  else empty

private theorem single_eq (path : List Ancestor) :
    (path.find? (·.parent.kind != .labeledStatement)).any (fun a => body a.parent.kind) =
      single path := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
    rw [List.find?_cons, single]
    by_cases h : (a.parent.kind == .labeledStatement) = true
    · simp only [bne, h, Bool.not_true, ↓reduceIte]
      exact ih
    · simp only [bne, h, Bool.not_false, Option.any_some, Bool.false_eq_true, ↓reduceIte]

private theorem permitted (kind : DeclarationKind) (on : Bool) (span : Span) : (do
    guard (kind != .var)
    guard on
    return span) = if lexical (some kind) && on then some span else none := by
  cases kind <;> cases on <;> rfl

private theorem block_run (env : CheckEnv) (v : Visit) : blockless.run env v =
    if v.node.kind == .variableStatement then (declared v.node v.path).unblocked else none := by
  have shape : blockless.run env v =
      (statementKind v).bind fun kind => do
        guard (kind != .var)
        let a ← v.path.find? (·.parent.kind != .labeledStatement)
        guard (body a.parent.kind)
        return v.node.span := rfl
  rw [shape, statementKind, declared, ← single_eq]
  cases v.node.kind == .variableStatement with
  | false => rfl
  | true =>
    cases v.node.atRole "declarationList" with
    | none => rfl
    | some xs =>
      change (xs.flags.declarationKind).bind _ = if lexical xs.flags.declarationKind && _ then _ else _
      cases xs.flags.declarationKind with
      | none => rfl
      | some kind =>
        cases v.path.find? (·.parent.kind != .labeledStatement) with
        | none => cases kind <;> rfl
        | some a =>
          simp only [Option.any_some]
          exact permitted kind (body a.parent.kind) v.node.span

private theorem modifier_run (env : CheckEnv) (v : Visit) : modified.run env v =
    if v.node.kind == .variableStatement then (declared v.node v.path).modifiers else none := by
  have shape : modified.run env v =
      (statementKind v).bind fun kind => do
        guard kind.resource
        let m ← (v.node.childrenAt "modifiers").find? fun m => forbidden m.kind
        return m.span := rfl
  rw [shape, statementKind, declared]
  cases v.node.kind == .variableStatement with
  | false => rfl
  | true =>
    cases v.node.atRole "declarationList" with
    | none => rfl
    | some xs =>
      change (xs.flags.declarationKind).bind _ = if resource xs.flags.declarationKind then _ else _
      cases xs.flags.declarationKind with
      | none => rfl
      | some kind =>
        unfold modifier
        cases (v.node.childrenAt "modifiers").find? fun m => forbidden m.kind <;> cases kind <;> rfl

private theorem scope_eq (path : List Ancestor) :
    (path.find? (·.parent.kind.jumpBoundary)).any
        (fun p => p.parent.kind == .classStaticBlockDeclaration) = LoopCheck.inside path := by
  unfold LoopCheck.inside AbruptCheck.boundary
  cases path.find? (·.parent.kind.jumpBoundary) <;> rfl

private def admitted (loop direct inClause : Bool) : Bool :=
  if loop then false else !(direct && inClause)

private def settled (on ambient uses loop direct inClause still inStatic limited : Bool)
    (span : Span) (word : Option Span) : Option Span := do
  guard (on && !ambient && uses)
  guard (!loop)
  guard (!(direct && inClause))
  guard (still == inStatic)
  if inStatic then return span
  guard limited
  word

private theorem await_run (inStatic : Bool) (env : CheckEnv) (v : Visit) :
    resourceAwait inStatic env v =
      if v.node.kind == .variableDeclarationList && (waits v.node && !v.node.flags.ambient &&
          placed v.path) && (LoopCheck.inside v.path == inStatic) then
        if inStatic then some v.node.span
        else if LoopCheck.restricted env v then OperandCheck.tokenAt env v.node.span.start
        else none
      else none := by
  have shape : resourceAwait inStatic env v = (do
      guard (v.node.kind == .variableDeclarationList && !v.node.flags.ambient && waits v.node)
      let a ← v.path.head?
      guard (!(a.parent.kind == .forInStatement))
      guard (!(a.parent.kind == .variableStatement && v.path[1]?.any
        (fun p => p.parent.kind == .caseClause || p.parent.kind == .defaultClause)))
      guard ((v.path.find? (·.parent.kind.jumpBoundary)).any
        (fun p => p.parent.kind == .classStaticBlockDeclaration) == inStatic)
      if inStatic then return v.node.span
      guard (LoopCheck.restricted env v)
      OperandCheck.tokenAt env v.node.span.start) := rfl
  have second : v.path[1]?.any
      (fun p => p.parent.kind == .caseClause || p.parent.kind == .defaultClause) = clause v.path := by
    unfold clause
    cases v.path[1]? <;> rfl
  rw [shape, scope_eq, second, placed]
  generalize clause v.path = inClause
  generalize LoopCheck.inside v.path = still
  generalize LoopCheck.restricted env v = limited
  generalize OperandCheck.tokenAt env v.node.span.start = word
  generalize v.node.span = span
  generalize (v.node.kind == .variableDeclarationList) = on
  generalize v.node.flags.ambient = ambient
  generalize waits v.node = uses
  cases v.path.head? with
  | none => cases on <;> cases ambient <;> cases uses <;> rfl
  | some a =>
    change settled on ambient uses (a.parent.kind == .forInStatement)
      (a.parent.kind == .variableStatement) inClause still inStatic limited span word =
      if on && (uses && !ambient && admitted (a.parent.kind == .forInStatement)
        (a.parent.kind == .variableStatement) inClause) && (still == inStatic) then
        if inStatic then some span else if limited then word else none
      else none
    generalize (a.parent.kind == .forInStatement) = loop
    generalize (a.parent.kind == .variableStatement) = direct
    cases on <;> cases ambient <;> cases uses <;> cases loop <;> cases direct <;>
      cases inClause <;> cases still <;> cases inStatic <;> cases limited <;> rfl

theorem result_eq (env : CheckEnv) (v : Visit) : result env v = evaluate env v := by
  have shape : result env v = ⟨blockless.run env v, modified.run env v,
    resourceAwait false env v, resourceAwait true env v⟩ := rfl
  rw [shape, block_run, modifier_run, await_run, await_run, evaluate]
  by_cases a : v.node.kind = .variableStatement
  · rw [a, declared]
    cases v.node.atRole "declarationList" <;> rfl
  · simp only [beq_eq_false_iff_ne.mpr a, Bool.false_eq_true, ↓reduceIte, waiting]
    cases v.node.kind == .variableDeclarationList <;>
      cases waits v.node && !v.node.flags.ambient && placed v.path <;>
      cases LoopCheck.inside v.path <;> cases LoopCheck.restricted env v <;> rfl

end Spec.TypeScript.Full.ResourceCheck
