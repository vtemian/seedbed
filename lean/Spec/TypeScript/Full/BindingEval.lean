import Spec.TypeScript.Full.Rules.Binding
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

def Node.bindingParts : Node → Option (Option Node × Option Node × Node × Option Node)
  | .mk _ .bindingElement fields _ =>
    let .optional dots (.optional key (.child name (.optional init .nil))) := fields
    some (dots, key, name, init)
  | _ => none

variable {ctx : Initial.Context} {dots key init : Option Node} {name : Node}

theorem Node.bindingParts_binding :
    (binding ctx dots key name init).bindingParts = some (dots, key, name, init) := by rfl

theorem Node.bindingParts_elision (span : Span) (flags : Flags) :
    (Node.mk span .omittedExpression .nil flags).bindingParts = none := by rfl

theorem Node.binding_inj {dots' key' init' : Option Node} {name' : Node} :
    binding ctx dots key name init = binding ctx dots' key' name' init' ↔
      dots = dots' ∧ key = key' ∧ name = name' ∧ init = init' := by
  constructor
  · intro h
    simpa [bindingParts_binding] using congrArg Node.bindingParts h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem Node.binding_span :
    (binding ctx dots key name init).span =
      ⟨(dots.getD (key.getD name)).span.start, (init.getD name).span.stop⟩ := by rfl

theorem Node.binding_children :
    (binding ctx dots key name init).children =
      dots.toList ++ key.toList ++ (name :: init.toList) := by
  simp [binding, inContext, children, Fields.children]

end Spec.TypeScript.Full
