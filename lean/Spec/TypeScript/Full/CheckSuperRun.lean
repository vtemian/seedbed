import Spec.TypeScript.Full.CheckMetaRun
import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full.SuperCheck

abbrev Fault := Alternative .super_check

def computed := superChecks[0]'(by decide)
def call := superChecks[1]'(by decide)
def member := superChecks[2]'(by decide)
def base := superChecks[3]'(by decide)

def extendTypes (n : Node) : Bool := (n.atRole "types").isSome

def inherits (clauses : List Node) : Bool :=
  (clauses.find? extendsClause).any extendTypes

theorem inherits_cons (n : Node) (ns : List Node) :
    inherits (n :: ns) = if extendsClause n then extendTypes n else inherits ns := by
  simp only [inherits, List.find?_cons]
  cases extendsClause n <;> rfl

def admissible (invoke : Bool) (n : Node) : Bool :=
  if invoke then n.kind == .«constructor» else
    !(n.kind == .«constructor» && n.hasModifier .staticKeyword)

def ownerIssue (invoke key : Bool) (m owner : Node) : Option Fault :=
  let issue := some (illegalSuper invoke key)
  if !admissible invoke m then issue
  else if owner.kind == .objectLiteralExpression then none
  else if !owner.kind.classLike then issue
  else if inherits (owner.childrenAt "heritageClauses") then none else some ⟨"base", by decide⟩

theorem member_cons (invoke key : Bool) (m : Node) (a : Ancestor) (rest : List Ancestor) :
    superMember invoke key m (a :: rest) = ownerIssue invoke key m a.parent := by
  simp only [superMember, List.head?_cons, ownerIssue, admissible, Node.hasModifier,
    Kind.classLike, bne, hasBase, inherits, extendTypes]
  cases invoke <;> cases m.kind == .«constructor» <;>
    cases (m.childrenAt "modifiers").any (·.kind == .staticKeyword) <;>
      first
      | rfl
      | cases a.parent.kind == .classDeclaration <;> cases a.parent.kind == .classExpression <;> rfl

inductive Route
  | computed | decorator | arrow | boundary | member | pass

def route : Kind → Route
  | .computedPropertyName => .computed
  | .decorator => .decorator
  | .arrowFunction => .arrow
  | .functionDeclaration | .functionExpression => .boundary
  | .propertyDeclaration | .propertySignature | .methodDeclaration | .methodSignature
  | .«constructor» | .getAccessor | .setAccessor | .classStaticBlockDeclaration => .member
  | _ => .pass

theorem advance (invoke key : Bool) (a : Ancestor) (xs : List Ancestor) :
    superPath invoke key 0 (a :: xs) =
      match route a.parent.kind with
      | .computed => superPath invoke true 1 xs
      | .decorator => superPath invoke key (decoratorSkip xs) xs
      | .arrow =>
        if invoke then some (illegalSuper invoke key) else superPath invoke key 0 xs
      | .boundary => some (illegalSuper invoke key)
      | .member => superMember invoke key a.parent xs
      | .pass => superPath invoke key 0 xs := by
  rw [superPath]
  cases a.parent.kind <;> rfl

theorem skip (invoke key : Bool) (a : Ancestor) (xs : List Ancestor) (i : Nat) :
    superPath invoke key (i + 1) (a :: xs) = superPath invoke key i xs := by
  rw [superPath]

def selected (n : Node) (path : List Ancestor) : Option Fault :=
  if n.kind == .superKeyword then superPath (MetaCheck.called path) false 0 path else none

def range (s : Span) (issue : Option Fault) (label : String) : Option Span := do
  let hit ← issue
  guard (hit.val == label)
  return s

theorem range_eq (env : CheckEnv) (v : Visit) (label : Fault) :
    (superCheck label).run env v = range v.node.span (selected v.node v.path) label.val := by
  unfold selected
  change (do
    guard (v.node.kind == .superKeyword)
    let issue ← superPath (MetaCheck.called v.path) false 0 v.path
    guard (issue.val == label.val)
    return v.node.span) = _
  cases v.node.kind == .superKeyword <;> rfl

end Spec.TypeScript.Full.SuperCheck
