import Spec.TypeScript.Full.FileSelection

namespace Spec.TypeScript.Full.FileSelectionExamples

private def passes (kind : FileKind) (text : String) : Option (List FilePass) :=
  let src := Initial.ascii text
  match firstPass src kind 0 (Nat.zero_le _) with
  | .error _ => none
  | .ok first =>
    match selectPass (needsReparse first) 0 (Nat.zero_le _) (firstCursor first) with
    | .error _ => none
    | .ok selected => some (selected.items.map FileElement.pass)

example : passes .ts "await(x);y;export {};" =
    some [.reparse, .first, .first] := by decide +kernel

example : passes .ts "await(x);y;" = some [.first, .first] := by decide +kernel

example : passes .dts "await(x);y;export {};" =
    some [.first, .first, .first] := by decide +kernel

example : passes .tsx "await\nx;y;export {};" =
    some [.reparse, .reparse, .reparse] := by decide +kernel

example : passes .tsx "await\nx;y;" = some [.first, .first, .first] := by decide +kernel

example : passes .ts "await /x/;export {};" = some [.reparse, .first] := by decide +kernel

example : passes .ts "await /x/;" = none := by decide +kernel

end Spec.TypeScript.Full.FileSelectionExamples
