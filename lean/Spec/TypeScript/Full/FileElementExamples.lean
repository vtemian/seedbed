import Spec.TypeScript.Full.FileElement

namespace Spec.TypeScript.Full.FileElementExamples

private def mark (kind : FileKind) (text : String) : Option (Nat × Bool × Bool) :=
  let src := Initial.ascii text
  match firstElement kind 0 (Nat.zero_le src.length) with
  | .error _ => none
  | .ok e => some (e.val.item.stop, e.val.mark.candidate, e.val.diagnostic.isSome)

example : mark .ts " /*a*/ await(x);y;" = some (16, true, false) := by decide +kernel
example : mark .tsx "await\nx;" = some (5, true, false) := by decide +kernel
example : mark .ts "await /x/;export {};" = some (10, true, true) := by decide +kernel
example : mark .dts "await /x/;export {};" = none := by decide +kernel
example : mark .ts "obj.await(x);" = some (13, false, false) := by decide +kernel

end Spec.TypeScript.Full.FileElementExamples
