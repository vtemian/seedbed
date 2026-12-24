import Spec.TypeScript.Full.CheckHeritage
import Spec.TypeScript.Full.CheckDecorator
import Spec.TypeScript.Full.CheckSlotsLookup

namespace Spec.TypeScript.Full.NameChain

inductive Mode where
  | entity
  | decorator
  | receiver

def accepts : Mode → Node → Bool
  | .entity => Node.entityNameExpression
  | .decorator => decoratorChain true
  | .receiver => decoratorChain false

inductive Route where
  | leaf | wrapper | property | call | other

def route : Kind → Route
  | .identifier => .leaf
  | .nonNullExpression | .expressionWithTypeArguments => .wrapper
  | .propertyAccessExpression => .property
  | .callExpression => .call
  | _ => .other

inductive Action where
  | done (b : Bool)
  | next (m : Mode)

def act (m : Mode) (n : Node) : Action :=
  match route n.kind, m with
  | .leaf, _ => .done true
  | .wrapper, .entity => .done false
  | .wrapper, _ => .next m
  | .property, .entity =>
    if (n.atRole "name").any (·.kind == .identifier) then .next .entity else .done false
  | .property, _ | .call, .decorator =>
    if n.hasRole "questionDotToken" then .done false else .next .receiver
  | _, _ => .done false

theorem smaller {n e : Node} (hit : n.atRole "expression" = some e) : sizeOf e < sizeOf n := by
  unfold Node.atRole at hit
  obtain ⟨⟨key, child⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact Node.role_lt (key := key) (List.mem_of_find?_eq_some eq)

def answer (n : Node) : Action → Bool
  | .done b => b
  | .next m => (n.atRole "expression").any (accepts m)

private theorem property (m : Mode) (s : Span) (base : Node) (dot : Option Node) (key : Node)
    (flags : Flags) :
    let n := Node.mk s .propertyAccessExpression (.child base (.optional dot (.child key .nil))) flags
    accepts m n = answer n (act m n) := by
  have eq (token : Option Node) :
      (key.kind == .identifier && base.entityNameExpression) =
        answer (.mk s .propertyAccessExpression (.child base (.optional token (.child key .nil))) flags)
          (if key.kind == .identifier then .next .entity else .done false) := by
    cases key.kind == .identifier <;> rfl
  dsimp only
  cases dot <;> cases m <;> first | rfl | exact eq _

private theorem call (s : Span) (base : Node)
    (tail : Fields Node [.optionalMany "typeArguments", .many "arguments"]) (flags : Flags) :
    let n := Node.mk s .callExpression (.child base (.optional none tail)) flags
    accepts .decorator n = answer n (act .decorator n) := by
  intro n
  have empty : n.childrenAt "questionDotToken" = [] :=
    (CheckView.lookup (n := n) (k := 1) (cell := ⟨"questionDotToken", .one none⟩) rfl).1
  have absent : n.hasRole "questionDotToken" = false := by
    rw [Node.hasRole, CheckView.atRole_eq, empty]
    rfl
  change _ = answer n (if n.hasRole "questionDotToken" then .done false else .next .receiver)
  rw [absent]
  rfl

theorem unroll (m : Mode) (n : Node) : accepts m n = answer n (act m n) := by
  obtain ⟨s, k, payload, flags⟩ := n
  cases k <;> try (cases m <;> rfl)
  case propertyAccessExpression =>
    cases payload with
    | child base tail =>
      cases tail with
      | optional dot rest =>
        cases rest with
        | child key final =>
          cases final
          exact property m s base dot key flags
  case callExpression =>
    cases payload with
    | child base tail =>
      cases tail with
      | optional dot rest =>
        cases dot <;> cases m <;> first | rfl | exact call s base rest flags
  case nonNullExpression => cases payload <;> cases m <;> rfl
  case expressionWithTypeArguments => cases payload <;> cases m <;> rfl

end Spec.TypeScript.Full.NameChain
