import Spec.TypeScript.Checked

namespace Spec.TypeScript.Initial.Examples

private inductive Outcome where
  | hit (next : Nat)
  | fail (reason : Failure)
  | violation (error : Violation)
  deriving DecidableEq

private def checked (text : String) (mode : Mode := .tsx) : Outcome :=
  match parseChecked (ascii text) mode with
  | .hit _ pos _ => .hit pos
  | .fail reason => .fail reason
  | .violation error => .violation error

example : checked "<a x={1} x={2}/>;" = .violation (.duplicateJsxAttribute 9) :=
  by decide +kernel

example : checked "<a x={1} X={2}/>;" = .hit 17 := by decide +kernel

example : checked "<a x={<b x={2}/>}/>;" = .hit 20 := by decide +kernel

example : checked "<a x={<b y={1} y={2}/>} x={3}/>;" =
    .violation (.duplicateJsxAttribute 15) := by decide +kernel

example : checked "<a x={1} x={<b y={2} y={3}/>}/>;" =
    .violation (.duplicateJsxAttribute 9) := by decide +kernel

example : checked "<a x={1}/>; <b x={2}/>;" = .hit 23 := by decide +kernel

example : checked "<a x={1} x={2}/>; )" = .fail (.syntaxError 18) := by decide +kernel
example : checked "<a x={1} x={2}/>; /*" =
    .fail (.lexical ⟨.unterminatedComment, 20⟩) := by decide +kernel

example : checked "const id = <T>(x:T)=>x;" .ts = .hit 23 := by decide +kernel
example : checked "<a/>;" .ts = .fail (.syntaxError 0) := by decide +kernel
example : checked "if (ok) /x;" .ts =
    .fail (.lexical ⟨.unterminatedRegex, 8⟩) := by decide +kernel

end Spec.TypeScript.Initial.Examples
