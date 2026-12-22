import Spec.TypeScript.Full.Checks
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.EnumCheckExamples

private def names (text : String) : Option (List Span) :=
  match Initial.run grammar (Initial.ascii text) 70 .declaration (.root .ts) 0 with
  | .hit tree _ _ => some tree.privateEnumNames
  | _ => none

example : names "enum E{#x=22,'#ok',#z}" = some [⟨7, 9⟩, ⟨19, 21⟩] := by decide +kernel
example : names "enum E{X=1, '#ok'}" = some [] := by decide +kernel
example : names "enum E{,}" = none := by decide +kernel

end Spec.TypeScript.Full.EnumCheckExamples
