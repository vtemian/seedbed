import Spec.TypeScript.Checks
import Spec.TypeScript.Grammar

namespace Spec.TypeScript.Initial.Examples

private def checked (text : String) : Option (Option Violation) :=
  let src := ascii text
  match parse src .tsx 32 with
  | .fail _ => none
  | .hit tree _ _ => some (check src tree)

example : checked "<a x={1} x={2}/>;" = some (some (.duplicateJsxAttribute 9)) :=
  by decide +kernel

example : checked "<a x={1} X={2}/>;" = some none := by decide +kernel

example : checked "<a x={<b x={2}/>}/>;" = some none := by decide +kernel

example : checked "<a x={<b y={1} y={2}/>} x={3}/>;" =
    some (some (.duplicateJsxAttribute 15)) := by decide +kernel

example : checked "<a x={1} x={<b y={2} y={3}/>}/>;" =
    some (some (.duplicateJsxAttribute 9)) := by decide +kernel

example : checked "<a x={1}/>; <b x={2}/>;" = some none := by decide +kernel

end Spec.TypeScript.Initial.Examples
