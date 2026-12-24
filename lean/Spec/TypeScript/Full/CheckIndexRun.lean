import Spec.TypeScript.Full.CheckIndex

namespace Spec.TypeScript.Full.IndexCheck

inductive Fault where
  | modifier | arity | rest | parameterModifier | optional | initializer | untyped | result

def Fault.key : Fault → Alternative .index_check
  | .modifier => ⟨"modifier", by decide⟩
  | .arity => ⟨"arity", by decide⟩
  | .rest => ⟨"rest", by decide⟩
  | .parameterModifier => ⟨"parameter_modifier", by decide⟩
  | .optional => ⟨"optional", by decide⟩
  | .initializer => ⟨"initializer", by decide⟩
  | .untyped => ⟨"untyped", by decide⟩
  | .result => ⟨"result", by decide⟩

abbrev Problem := Option (Fault × Span)

structure Report where
  problem : Problem
  comma : Option Span

def inClass (v : Visit) : Bool := v.path.head?.any (·.parent.kind.classLike)

inductive Policy where
  | owner (inClass : Bool)
  | parameter

def Policy.reject : Policy → Node → Bool
  | .owner cls, m => m.kind != .readonlyKeyword && !(cls && m.kind == .staticKeyword)
  | .parameter, m => m.kind != .decorator

def bad (n : Node) (policy : Policy) : Option Node :=
  (n.childrenAt "modifiers").find? policy.reject

theorem modifier_eq (v : Visit) : bad v.node (.owner (inClass v)) = indexModifier v := rfl

theorem parameter_bad (p : Node) : (bad p .parameter).isSome =
    (p.childrenAt "modifiers").any (·.kind != .decorator) := by
  unfold bad
  generalize p.childrenAt "modifiers" = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.kind != .decorator <;>
      simp only [List.find?_cons, List.any_cons, Policy.reject, h, Bool.false_or,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte] <;> first | exact ih | rfl

def tail (n p : Node) (key : Span) : Problem := do
  if let some q := p.atRole "questionToken" then return (.optional, q.span)
  if p.hasRole "initializer" then return (.initializer, key)
  if !(p.hasRole "type") then return (.untyped, key)
  guard (!(n.hasRole "type"))
  return (.result, n.span)

def checkParam (n p : Node) (single : Bool) : Problem := do
  let k ← p.atRole "name"
  if !single then return (.arity, k.span)
  if let some dots := p.atRole "dotDotDotToken" then return (.rest, dots.span)
  if (bad p .parameter).isSome then return (.parameterModifier, k.span)
  tail n p k.span

def checkList (n : Node) (xs : Initial.Items Node) : Problem :=
  match xs.values.head? with
  | none => some (.arity, n.span)
  | some p => checkParam n p (xs.values.length == 1)

def trailing (xs : Initial.Items Node) : Option Span :=
  if xs.values.length == 1 && xs.trailingComma
  then some ⟨xs.span.stop - 1, xs.span.stop⟩ else none

def owner (m : Node) : Problem :=
  if m.kind != .decorator then some (.modifier, m.span) else none

def result (v : Visit) : Report :=
  if v.node.kind == .indexSignature then
    match bad v.node (.owner (inClass v)) with
    | some m => ⟨owner m, none⟩
    | none =>
      match v.node.itemsAt "parameters" with
      | none => ⟨none, none⟩
      | some xs => ⟨checkList v.node xs, trailing xs⟩
  else ⟨none, none⟩

theorem comma_eq (env : CheckEnv) (v : Visit) :
    (result v).comma = indexComma env v := by
  unfold result indexComma
  rw [modifier_eq]
  cases v.node.kind == .indexSignature
  · rfl
  cases indexModifier v
  · cases v.node.itemsAt "parameters" with
    | none => rfl
    | some xs =>
      change trailing xs = (do
        guard (xs.values.length == 1 && xs.trailingComma)
        return ⟨xs.span.stop - 1, xs.span.stop⟩)
      unfold trailing
      cases xs.values.length == 1 && xs.trailingComma <;> rfl
  · rfl

def encoded (p : Problem) := p.map fun f => (f.1.key, f.2)

private theorem param_eq (n p : Node) (single : Bool) :
    encoded (checkParam n p single) = (do
      let k ← p.atRole "name"
      if !single then return (Fault.arity.key, k.span)
      if let some dots := p.atRole "dotDotDotToken" then return (Fault.rest.key, dots.span)
      if (p.childrenAt "modifiers").any (·.kind != .decorator) then
        return (Fault.parameterModifier.key, k.span)
      if let some q := p.atRole "questionToken" then return (Fault.optional.key, q.span)
      if p.hasRole "initializer" then return (Fault.initializer.key, k.span)
      if !(p.hasRole "type") then return (Fault.untyped.key, k.span)
      guard (!(n.hasRole "type"))
      return (Fault.result.key, n.span)) := by
  unfold checkParam tail
  rw [parameter_bad]
  cases p.atRole "name" with
  | none => rfl
  | some k =>
    cases single
    · rfl
    cases p.atRole "dotDotDotToken"
    case some => rfl
    cases (p.childrenAt "modifiers").any (·.kind != .decorator)
    case true => rfl
    cases p.atRole "questionToken"
    case some => rfl
    cases p.hasRole "initializer"
    case true => rfl
    cases p.hasRole "type"
    case false => rfl
    cases n.hasRole "type" <;> rfl

private theorem list_eq (n : Node) (xs : Initial.Items Node) :
    encoded (checkList n xs) = (do
      let some p := xs.values.head? | return (Fault.arity.key, n.span)
      let k ← p.atRole "name"
      if xs.values.length != 1 then return (Fault.arity.key, k.span)
      if let some dots := p.atRole "dotDotDotToken" then return (Fault.rest.key, dots.span)
      if (p.childrenAt "modifiers").any (·.kind != .decorator) then
        return (Fault.parameterModifier.key, k.span)
      if let some q := p.atRole "questionToken" then return (Fault.optional.key, q.span)
      if p.hasRole "initializer" then return (Fault.initializer.key, k.span)
      if !(p.hasRole "type") then return (Fault.untyped.key, k.span)
      guard (!(n.hasRole "type"))
      return (Fault.result.key, n.span)) := by
  unfold checkList
  cases xs.values.head? with
  | none => rfl
  | some p => exact param_eq n p (xs.values.length == 1)

theorem issue_eq (env : CheckEnv) (v : Visit) :
    encoded (result v).problem = indexIssue env v := by
  unfold result indexIssue
  dsimp only
  rw [modifier_eq]
  cases v.node.kind == .indexSignature
  · rfl
  cases indexModifier v with
  | some m =>
    change encoded (owner m) = (do
      guard (m.kind != .decorator)
      return (Fault.modifier.key, m.span))
    unfold owner
    cases m.kind != .decorator <;> rfl
  | none =>
    cases v.node.itemsAt "parameters" with
    | none => rfl
    | some xs => exact list_eq v.node xs

end Spec.TypeScript.Full.IndexCheck
