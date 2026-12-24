import Spec.TypeScript.Full.CheckMethodSteps

namespace Spec.TypeScript.Full.Methods

private def labels (text : String) : Option (List (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (candidates methodChecks file.env file.tree).map
    fun i => (i.rule, i.alternative.val, i.span)

example : labels "({*f();})" = some
    [(.method_check, "missing_body", ⟨6, 7⟩)] := by decide +kernel

example : labels "class C{*constructor();}" = some
    [(.method_check, "generator_name", ⟨9, 20⟩),
     (.generator_check, "missing_body", ⟨8, 9⟩)] := by decide +kernel

example : labels "declare class C{*g();}" = some
    [(.generator_check, "ambient", ⟨16, 17⟩)] := by decide +kernel

example : labels "({async *constructor(){}});" = some [] := by decide +kernel

end Spec.TypeScript.Full.Methods
