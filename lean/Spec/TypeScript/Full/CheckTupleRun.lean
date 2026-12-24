import Spec.TypeScript.Full.CheckTuple

namespace Spec.TypeScript.Full.TupleCheck

abbrev Choice := Alternative .tuple_check × Span

def optionalMember (n : Node) : Bool :=
  n.kind == .optionalType || (n.kind == .namedTupleMember && n.hasRole "questionToken")

def badType (t : Node) : Option Choice :=
  if t.kind == .optionalType then some (⟨"trailing_optional", by decide⟩, t.span)
  else if t.kind == .restType then some (⟨"misplaced_rest", by decide⟩, t.span)
  else none

def hasArray (onlyRest : Bool) (edges : List (String × Node)) : Bool :=
  edges.any fun e => (!onlyRest || restMember e.2) && arrayRest e.2

private theorem any_child (xs : List Node) (p : Node → Bool) :
    (xs.attach.any fun x => p x.val) = xs.any p := by
  calc
    _ = (xs.attach.map Subtype.val).any p := by rw [List.any_map]; rfl
    _ = _ := by rw [List.attach_map_subtype_val]

theorem array_eq (n : Node) : arrayRest n =
    if n.kind == .arrayType then true
    else if n.kind == .tupleType then hasArray true n.childRoles
    else if restWrapper n then hasArray false n.childRoles else false := by
  rw [arrayRest, any_child n.children
    (fun x => (if n.kind == .tupleType then restMember x else restWrapper n) && arrayRest x)]
  unfold hasArray
  rw [← n.childRoles_map, List.any_map]
  cases (n.kind == .arrayType)
  · cases (n.kind == .tupleType)
    · cases restWrapper n
      · simp [Function.comp_def, List.any_eq_true]
      · rfl
    · rfl
  · rfl

theorem order_eq (o r : Bool) (n : Node) (ns : List Node) :
    tupleOrder o r (n :: ns) =
      if optionalMember n then
        if r then some (⟨"optional_after_rest", by decide⟩, n.span) else tupleOrder true r ns
      else if restMember n then
        if r && arrayRest n then some (⟨"repeated_rest", by decide⟩, n.span)
        else tupleOrder o (r || arrayRest n) ns
      else if o then some (⟨"required", by decide⟩, n.span) else tupleOrder o r ns := by
  rw [tupleOrder]
  unfold optionalMember
  split <;> split <;> first | rfl | split <;> rfl

private theorem guard_eq {α : Type} (b : Bool) (x : Option α) :
    (do guard b; x) = if b then x else none := by
  cases b <;> rfl

theorem optional_eq (env : CheckEnv) (v : Visit) :
    optionalRest env v =
      if v.node.kind == .namedTupleMember && restMember v.node && optionalMember v.node
      then some v.node.span else none := by
  unfold optionalRest
  rw [guard_eq]
  by_cases on : v.node.kind = .namedTupleMember
  · simp [optionalMember, on]
  · simp [on]

theorem issue_eq (env : CheckEnv) (v : Visit) :
    tupleIssue env v =
      if v.node.kind == .tupleType then tupleOrder false false v.node.children
      else if v.node.kind == .namedTupleMember then (v.node.atRole "type").bind badType
      else none := by
  unfold tupleIssue
  dsimp only
  split
  · rfl
  · rw [guard_eq]
    split
    · cases v.node.atRole "type" with
      | none => rfl
      | some t =>
        change (if t.kind == .optionalType then
          some ((⟨"trailing_optional", by decide⟩ : Alternative .tuple_check), t.span)
          else (do guard (t.kind == .restType); return (⟨"misplaced_rest", by decide⟩, t.span))) =
            badType t
        rw [guard_eq]
        rfl
    · rfl

def required := tupleChecks[0]'(by decide)
def repeated := tupleChecks[1]'(by decide)
def afterRest := tupleChecks[2]'(by decide)
def optional := tupleChecks[3]'(by decide)
def trailing := tupleChecks[4]'(by decide)
def misplaced := tupleChecks[5]'(by decide)

def pick (key : Alternative .tuple_check) (choice : Option Choice) : Option Span := do
  let (found, span) ← choice
  guard (found == key)
  return span

theorem pick_eq (env : CheckEnv) (v : Visit) :
    required.run env v = pick ⟨"required", by decide⟩ (tupleIssue env v) ∧
    repeated.run env v = pick ⟨"repeated_rest", by decide⟩ (tupleIssue env v) ∧
    afterRest.run env v = pick ⟨"optional_after_rest", by decide⟩ (tupleIssue env v) ∧
    optional.run env v = optionalRest env v ∧
    trailing.run env v = pick ⟨"trailing_optional", by decide⟩ (tupleIssue env v) ∧
    misplaced.run env v = pick ⟨"misplaced_rest", by decide⟩ (tupleIssue env v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Spec.TypeScript.Full.TupleCheck
