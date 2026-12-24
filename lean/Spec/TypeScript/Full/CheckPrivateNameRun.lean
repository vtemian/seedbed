import Spec.TypeScript.Full.CheckMeta
import Spec.TypeScript.Full.CheckSourceKey

namespace Spec.TypeScript.Full.PrivateCheck

def reserved := metaChecks[3]'(by decide)
def outside := metaChecks[4]'(by decide)
def misplaced := metaChecks[5]'(by decide)

def classKind (k : Kind) : Bool := k == .classDeclaration || k == .classExpression

def enclosed (path : List Ancestor) : Bool := path.any fun a => classKind a.parent.kind

theorem enclosed_eq (n : Node) (path : List Ancestor) :
    (Visit.mk n path).insideClass = enclosed path := rfl

inductive Site where
  | access | loop | operator | other
  deriving DecidableEq

def site : Kind → Site
  | .propertyAccessExpression => .access
  | .forInStatement => .loop
  | .binaryExpression => .operator
  | _ => .other

inductive Place where
  | allowed | outside | misplaced

def membership (n : Node) (left : Bool) : Bool :=
  left && (n.atRole "operatorToken").any (·.kind == .inKeyword)

def within (n : Node) (s : Site) (key left : Bool) : Place :=
  if key then .allowed
  else match s with
    | .loop => .allowed
    | .operator => if membership n left then .allowed else .misplaced
    | .access | .other => .misplaced

def headPlace (inner : Bool) (a : Ancestor) : Place :=
  let s := site a.parent.kind
  let key := a.role == "name"
  if key && !(s == .access) then .allowed
  else if !inner then .outside
  else within a.parent s key (a.role == "left")

def place (path : List Ancestor) : Place :=
  match path.head? with
  | none => .allowed
  | some a => headPlace (enclosed path) a

structure Result where
  reserved : Option Span
  outside : Option Span
  misplaced : Option Span

def result (env : CheckEnv) (v : Visit) : Result :=
  ⟨reserved.run env v, outside.run env v, misplaced.run env v⟩

def located (name : Option Span) (s : Span) : Place → Result
  | .allowed => ⟨name, none, none⟩
  | .outside => ⟨name, some s, none⟩
  | .misplaced => ⟨name, none, some s⟩

def reservedName (src : Source) (s : Span) : Option Span :=
  if SourceKey.value src s .privateName == some (Initial.ascii "constructor") then some s else none

def tested (key inner left inWord access loop operator : Bool) : Place :=
  if key && !access then .allowed
  else if !inner then .outside
  else if key || loop || (operator && left && inWord) then .allowed
  else .misplaced

private def shape (key inner left inWord : Bool) (s : Site) : Place :=
  if key && !(s == .access) then .allowed
  else if !inner then .outside
  else if key then .allowed
  else match s with
    | .loop => .allowed
    | .operator => if left && inWord then .allowed else .misplaced
    | .access | .other => .misplaced

theorem headPlace_eq (inner : Bool) (a : Ancestor) :
    headPlace inner a = tested (a.role == "name") inner (a.role == "left")
      ((a.parent.atRole "operatorToken").any (·.kind == .inKeyword))
      (a.parent.kind == .propertyAccessExpression) (a.parent.kind == .forInStatement)
      (a.parent.kind == .binaryExpression) := by
  change shape (a.role == "name") inner (a.role == "left")
    ((a.parent.atRole "operatorToken").any (·.kind == .inKeyword)) (site a.parent.kind) = _
  generalize (a.parent.atRole "operatorToken").any (·.kind == .inKeyword) = inWord
  generalize (a.role == "name") = key
  generalize (a.role == "left") = left
  generalize a.parent.kind = k
  cases k <;> cases key <;> cases inner <;> cases left <;> cases inWord <;> rfl

private theorem table (s : Span) (word key inner left inWord access loop operator : Bool) :
    Result.mk
      (do guard True
          guard word
          return s)
      (do guard True
          guard (!key || access)
          guard (!inner)
          return s)
      (do guard True
          guard (!key || access)
          guard (inner && !loop && !key)
          guard (!(operator && left && inWord))
          return s) =
    located (if word then some s else none) s
      (tested key inner left inWord access loop operator) := by
  cases word <;> cases key <;> cases inner <;> cases left <;> cases inWord <;> cases access <;>
    cases loop <;> cases operator <;> rfl

theorem absent (env : CheckEnv) (n : Node) (path : List Ancestor)
    (off : (n.kind == .privateIdentifier) = false) :
    result env ⟨n, path⟩ = ⟨none, none, none⟩ := by
  change Result.mk
    (do guard (n.kind == .privateIdentifier); _)
    (do guard (n.kind == .privateIdentifier); _)
    (do guard (n.kind == .privateIdentifier); _) = _
  rw [off]
  rfl

theorem present (env : CheckEnv) (n : Node) (path : List Ancestor)
    (on : (n.kind == .privateIdentifier) = true) :
    result env ⟨n, path⟩ = located (reservedName env.src n.span) n.span (place path) := by
  change Result.mk
    (do guard (n.kind == .privateIdentifier)
        guard (SourceKey.value env.src n.span .privateName == some (Initial.ascii "constructor"))
        return n.span)
    (do guard (n.kind == .privateIdentifier)
        let a ← path.head?
        guard (a.role != "name" || a.parent.kind == .propertyAccessExpression)
        guard (!enclosed path)
        return n.span)
    (do guard (n.kind == .privateIdentifier)
        let a ← path.head?
        guard (a.role != "name" || a.parent.kind == .propertyAccessExpression)
        guard (enclosed path && a.parent.kind != .forInStatement && a.role != "name")
        guard (!(a.parent.kind == .binaryExpression && a.role == "left" &&
          (a.parent.atRole "operatorToken").any (·.kind == .inKeyword)))
        return n.span) = _
  rw [on, reservedName, place]
  cases path.head? with
  | none =>
    cases SourceKey.value env.src n.span .privateName == some (Initial.ascii "constructor") <;> rfl
  | some a =>
    simp only [headPlace_eq]
    exact table ..

end Spec.TypeScript.Full.PrivateCheck
