import Spec.TypeScript.Full.CheckLoopHead

namespace Spec.TypeScript.Full.LoopCheck

def key (d : Node) := (d.atRole "name").map (·.span)

theorem field_init (d : Node) :
    field false (some [d]) = if (d.atRole "initializer").isSome then key d else none := by
  change (do guard (d.atRole "initializer").isSome; return (← d.atRole "name").span) = _
  unfold key
  cases d.atRole "initializer" <;> cases d.atRole "name" <;> rfl

theorem field_type (d : Node) :
    field true (some [d]) = if (d.atRole "initializer").isNone && (d.atRole "type").isSome
      then key d else none := by
  change (do
    guard ((d.atRole "initializer").isNone && (d.atRole "type").isSome)
    return (← d.atRole "name").span) = _
  unfold key
  cases d.atRole "initializer" <;> cases d.atRole "type" <;> cases d.atRole "name" <;> rfl

theorem second_many (env : CheckEnv) (first nextDecl : Node) (rest : List Node) :
    second env (some (first :: nextDecl :: rest)) = OperandCheck.tokenAt env nextDecl.span.start := rfl

end Spec.TypeScript.Full.LoopCheck
