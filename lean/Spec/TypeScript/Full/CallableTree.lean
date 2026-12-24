import Spec.TypeScript.Full.Rules.Callable
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial (Items)

def Node.callableParts : Node → Option (Option (Items Node) × Option (Items Node) × Items Node × Node)
  | .mk _ .functionType fields _ =>
    let .optionalMany types (.many params (.child result _)) := fields
    some (none, types, params, result)
  | .mk _ .constructorType fields _ =>
    let .optionalMany mods (.optionalMany types (.many params (.child result _))) := fields
    some (mods, types, params, result)
  | _ => none

variable {ctx : Initial.Context} {types : Option Delimited} {parameters : Delimited}
  {result : Node} {pos : Nat} {modifier : Option Token} {keyword : Token}

theorem Node.functionType_parts :
    (functionType ctx types parameters result).callableParts =
      some (none, types.map Delimited.items, parameters.items, result) := rfl

theorem Node.constructorType_parts :
    (constructorType ctx pos modifier keyword types parameters result).callableParts =
      some (modifier.map (fun t => Items.mk ⟨pos, t.span.stop⟩
        [inContext ctx t.span .abstractKeyword .nil] false),
        types.map Delimited.items, parameters.items, result) := rfl

theorem Node.functionType_info :
    let n := functionType ctx types parameters result
    n.kind = .functionType ∧ n.flags = .ofContext ctx ∧
      n.span = ⟨(types.getD parameters).span.start, result.span.stop⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem Node.constructorType_info :
    let n := constructorType ctx pos modifier keyword types parameters result
    n.kind = .constructorType ∧ n.flags = .ofContext ctx ∧
      n.span = ⟨(modifier.getD keyword).span.start, result.span.stop⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem Node.functionType_children :
    (functionType ctx types parameters result).children =
      types.toList.flatMap (fun t => t.items.values) ++ parameters.items.values ++ [result] := by
  cases types <;> simp [functionType, inContext, children, Fields.children]

theorem Node.constructorType_children :
    (constructorType ctx pos modifier keyword types parameters result).children =
      modifier.toList.map (fun t => inContext ctx t.span .abstractKeyword .nil) ++
        types.toList.flatMap (fun t => t.items.values) ++ parameters.items.values ++ [result] := by
  cases modifier <;> cases types <;> simp [constructorType, inContext, children, Fields.children]

theorem Node.functionType_generic_ne (ts : Delimited) :
    functionType ctx (some ts) parameters result ≠ functionType ctx none parameters result := by
  intro h
  simpa [functionType_parts] using congrArg callableParts h

theorem Node.constructorType_generic_ne (ts : Delimited) :
    constructorType ctx pos modifier keyword (some ts) parameters result ≠
      constructorType ctx pos modifier keyword none parameters result := by
  intro h
  simpa [constructorType_parts] using congrArg callableParts h

end Spec.TypeScript.Full
