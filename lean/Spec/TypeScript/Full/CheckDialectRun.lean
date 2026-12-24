import Spec.TypeScript.Full.CheckRoleSlots
import Spec.TypeScript.Full.CheckDialectRank

namespace Spec.TypeScript.Full.DialectCheck

def operand (e : Node) : Option Span :=
  if e.kind == .binaryExpression && (e.atRole "operatorToken").any (·.kind == .commaToken)
  then some e.span else none

private theorem guard_then (b : Bool) (x : Option Span) :
    (do guard b; x) = if b then x else none := by
  cases b <;> rfl

theorem comma_run (env : CheckEnv) (v : Visit) :
    comma.run env v = if v.node.kind == .jsxExpression then
      (v.node.atRole "expression").bind operand else none := by
  change (do
    guard (v.node.kind == Kind.jsxExpression)
    let e : Node ← v.node.atRole "expression"
    guard (e.kind == Kind.binaryExpression &&
      (e.atRole "operatorToken").any (fun n : Node => n.kind == Kind.commaToken))
    return e.span) = _
  rw [guard_then]
  split
  · cases v.node.atRole "expression" with
    | none => rfl
    | some e => exact guard_then _ (some e.span)
  · rfl

theorem assertion_run (env : CheckEnv) (v : Visit) :
    assertion.run env v = if env.kind.restrictAngles && v.node.kind == .typeAssertionExpression
      then some v.node.span else none :=
  guard_then _ (some v.node.span)

def unconstrained (p : Node) : Option Span :=
  if (p.atRole "constraint").isNone then some p.span else none

theorem constraint_absent {n : Node} (off : n.kind ≠ .typeParameter) :
    unconstrained n = some n.span := by
  have roles : ∀ k : Kind, k ≠ .typeParameter → "constraint" ∉ k.layout.map Slot.name := by
    intro k
    cases k <;> intro ne <;> first | contradiction | decide +kernel
  rw [unconstrained, CheckView.no_role (roles _ off)]
  rfl

def arrowList : Option (Initial.Items Node) → Option Span
  | some ⟨_, [p], false⟩ => unconstrained p
  | _ => none

private def pick : Node → Option Span
  | .mk _ .arrowFunction (.optionalMany _ (.optionalMany (some params) _)) _ => do
    let [p] := params.values | none
    guard (!params.trailingComma && (p.atRole "constraint").isNone)
    return p.span
  | _ => none

private theorem pick_eq (n : Node) : pick n =
    if n.kind == .arrowFunction then arrowList (n.itemsAt "typeParameters") else none := by
  by_cases h : n.kind = .arrowFunction
  · rw [ite_eq_left (beq_iff_eq.mpr h)]
    obtain ⟨span, kind, fs, flags⟩ := n
    change kind = .arrowFunction at h
    subst kind
    cases fs with
    | optionalMany mods rest =>
      cases rest with
      | optionalMany ts tail =>
        rcases ts with _ | ⟨_, values, trailing⟩
        · rfl
        rcases values with _ | ⟨p, _ | ⟨_, _⟩⟩
        · rfl
        · cases trailing
          · exact guard_then (p.atRole "constraint").isNone (some p.span)
          · rfl
        · rfl
  · rw [ite_eq_right (fun eq => h (beq_iff_eq.mp eq))]
    obtain ⟨_, k, fs, _⟩ := n
    change k ≠ .arrowFunction at h
    cases k <;> first | contradiction | rfl

theorem arrow_run (env : CheckEnv) (v : Visit) :
    arrow.run env v = if env.kind.restrictAngles then
      (if v.node.kind == .arrowFunction then arrowList (v.node.itemsAt "typeParameters") else none)
      else none := by
  rw [← pick_eq]
  change (do
    guard env.kind.restrictAngles
    let .mk _ .arrowFunction (.optionalMany _ (.optionalMany (some params) _)) _ := v.node | none
    let [p] := params.values | none
    guard (!params.trailingComma && (p.atRole "constraint").isNone)
    return p.span) = _
  rw [guard_then]
  split <;> rfl

end Spec.TypeScript.Full.DialectCheck
