import Spec.TypeScript.Full.CheckGenericSteps
import Spec.TypeScript.Full.CheckAngleSteps

namespace Spec.TypeScript.Full.Generics

private def labels (text : String) : Option (List (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (candidates (genericChecks ++ angleListChecks) file.env file.tree).map
    fun i => (i.rule, i.alternative.val, i.span)

example : labels "class any<>{}" = some
    [(.reserved_type_name, "class", ⟨6, 9⟩),
     (.angle_list, "empty_parameters", ⟨9, 11⟩)] := by decide +kernel

example : labels "type A<T,U=string,T> = U;" = some
    [(.generic_parameter, "required", ⟨18, 19⟩)] := by decide +kernel

example : labels "type A<T,T extends +1> = T;" = some
    [(.generic_parameter, "constraint", ⟨19, 20⟩)] := by decide +kernel

example : labels "class C<in out in T>{}" = some
    [(.generic_parameter, "repeated", ⟨15, 17⟩)] := by decide +kernel

example : labels "class C<T,\\u0054> {}" = some
    [(.generic_parameter, "duplicate", ⟨10, 16⟩)] := by decide +kernel

example : labels "type X = Box<C<>>;" = some
    [(.angle_list, "empty_arguments", ⟨14, 16⟩)] := by decide +kernel

example : labels "class C<T>{m<T>(){}}" = some [] := by decide +kernel

example : labels "import.defer<>('m'); import<>('m'); a?.b<>`x`" = some [] :=
  by decide +kernel

end Spec.TypeScript.Full.Generics
