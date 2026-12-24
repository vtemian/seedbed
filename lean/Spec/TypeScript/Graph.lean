import Spec.TypeScript.Form

namespace Spec.TypeScript.Initial.Graph

inductive Step where
  | scope (value : Scope)
  | guard | validate | look | attempt | cut | many | through | suffix | scopedSeq
  deriving DecidableEq

inductive Target where
  | numberAhead
  | stringAhead
  | malformedToken
  | peek (goal : Goal)
  | tok (goal : Goal) (kind : TokenKind)
  | name (goal : Goal) (role : NameRole)
  | ref (rule : Rule)
  deriving DecidableEq

structure Edge (r : Rule) where
  label : Alternative r
  path : List Step
  target : Target
  deriving DecidableEq

structure Info (r : Rule) where
  labels : List (Alternative r) := []
  edges : List (Edge r) := []
  deriving DecidableEq

variable {Out : Rule → Type} {r : Rule}

def Info.append (left right : Info r) : Info r :=
  ⟨left.labels ++ right.labels, left.edges ++ right.edges⟩

private def edge (owner : Option (Alternative r)) (path : List Step) (target : Target) :
    Except String (Info r) :=
  match owner with
  | none => .error "Untagged grammar edge"
  | some label => .ok { edges := [⟨label, path, target⟩] }

def inspect (owner : Option (Alternative r)) (path : List Step) :
    {α : Type} → Form Out r α → Except String (Info r)
  | _, .here | _, .context | _, .source => .ok {}
  | _, .peek goal => edge owner path (.peek goal)
  | _, .numberAhead => edge owner path .numberAhead
  | _, .stringAhead => edge owner path .stringAhead
  | _, .malformedToken => edge owner path .malformedToken
  | _, .tok goal kind => edge owner path (.tok goal kind)
  | _, .name goal role => edge owner path (.name goal role)
  | _, .ref callee => edge owner path (.ref callee)
  | _, .seq a b | _, .choice a b => do
    let left ← inspect owner path a
    let right ← inspect owner path b
    return left.append right
  | _, .scopedSeq _ a b => do
    let left ← inspect owner path a
    let right ← inspect owner (path ++ [.scopedSeq]) b
    return left.append right
  | _, .suffix _ a b => do
    let left ← inspect owner path a
    let right ← inspect owner (path ++ [.suffix]) b
    return left.append right
  | _, .map _ a => inspect owner path a
  | _, .within scope a => inspect owner (path ++ [.scope scope]) a
  | _, .guard _ a => inspect owner (path ++ [.guard]) a
  | _, .validate _ a => inspect owner (path ++ [.validate]) a
  | _, .look a | _, .observe a => inspect owner (path ++ [.look]) a
  | _, .attempt a => inspect owner (path ++ [.attempt]) a
  | _, .cut a => inspect owner (path ++ [.cut]) a
  | _, .many a => inspect owner (path ++ [.many]) a
  | _, .through _ a => inspect owner (path ++ [.through]) a
  | _, .tag name a => do
    if owner.isSome || path.contains .look then
      throw s!"Nested or lookahead-only tag {name.val}"
    let info ← inspect (some name) path a
    if info.edges.isEmpty then throw s!"Empty alternative {name.val}"
    return { info with labels := [name] }

def describe (g : Grammar Out) (rule : Rule) : Except String (Info rule) := do
  let some body := g rule | return {}
  let info ← inspect none [] body
  unless !info.labels.isEmpty && info.labels.Nodup do
    throw "Missing or duplicate tags"
  return info

end Spec.TypeScript.Initial.Graph
