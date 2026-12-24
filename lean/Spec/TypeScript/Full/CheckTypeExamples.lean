import Spec.TypeScript.Full.CheckTypeContextSteps
import Spec.TypeScript.Full.CheckPredicateState
import Spec.TypeScript.Full.CheckUniqueOwner

namespace Spec.TypeScript.Full.TypeCases

private def labels (text : String) : Option (List (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (candidates (typeContextChecks ++ predicateChecks ++ typeOperatorChecks)
    file.env file.tree).map fun i => (i.rule, i.alternative.val, i.span)

example : labels "type A=infer U" = some
    [(.type_context, "infer", ⟨7,14⟩)] := by decide +kernel

example : labels "type A=T extends (infer U)[]?U:T" = some [] := by decide +kernel

example : labels "interface I{x:T;[K in T]:U}" = some
    [(.type_context, "mapped_property", ⟨12,13⟩)] := by decide +kernel

example : labels "type F=({a:b}:T)=>a is U" = some
    [(.predicate_check, "missing", ⟨18,19⟩)] := by decide +kernel

example : labels "type F=({x}:T,x:U)=>x is V" = some [] := by decide +kernel

example : labels "type F=(...a:T[],x:T)=>a is U" = some [] := by decide +kernel

example : labels "let x:((unique symbol))" = some
    [(.type_operator_check, "constant", ⟨4,5⟩)] := by decide +kernel

example : labels "type A=readonly (A[])" = some
    [(.type_operator_check, "readonly", ⟨7,15⟩)] := by decide +kernel

example : labels "type A=readonly A[]" = some [] := by decide +kernel

end Spec.TypeScript.Full.TypeCases
