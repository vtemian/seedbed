import Spec.TypeScript.Full.CheckHeritageSteps
import Spec.TypeScript.Full.CheckDecoratorSteps

namespace Spec.TypeScript.Full.Heritage

private def labels (text : String) : Option (List (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (candidates (heritageChecks ++ decoratorChecks) file.env file.tree).map
    fun i => (i.rule, i.alternative.val, i.span)

example : labels "class C extends {}" = some
    [(.heritage_check, "empty", ⟨15, 15⟩)] := by decide +kernel

example : labels "class C extends A, ns.B<T> {}" = some
    [(.heritage_check, "multiple_bases", ⟨19, 21⟩)] := by decide +kernel

example : labels "class C extends A extends B {}" = some
    [(.heritage_check, "repeat_extends", ⟨18, 25⟩)] := by decide +kernel

example : labels "@a export @b class C{}" = some
    [(.decorator_check, "export_sides", ⟨10, 12⟩)] := by decide +kernel

example : labels "export @d default class C{}" = some
    [(.decorator_check, "placement", ⟨7, 9⟩)] := by decide +kernel

example : labels "@d().x class C extends {}" = some
    [(.decorator_check, "expression", ⟨1, 6⟩),
     (.heritage_check, "empty", ⟨22, 22⟩)] := by decide +kernel

example : labels "export default @a @b class C extends Base<T> implements ns.J {}" =
    some [] := by decide +kernel

end Spec.TypeScript.Full.Heritage
