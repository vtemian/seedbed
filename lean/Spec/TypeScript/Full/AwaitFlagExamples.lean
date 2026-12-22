import Spec.TypeScript.Full.AwaitFlag
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.AwaitFlagExamples

private def flag (text : String) : Option Bool :=
  let src := Initial.ascii text
  match Initial.run grammar src 70 .statement (.root .tsx) 0 with
  | .hit n stop _ => if stop == src.length then some (Node.possibleAwait src n) else none
  | .fail _ => none

example : flag "await(x);" = some true := by decide +kernel
example : flag "aw\\u0061it(x);" = some true := by decide +kernel
example : flag "\\u{61}wait;" = some true := by decide +kernel
example : flag "obj[await];" = some true := by decide +kernel
example : flag "({[await]:x});" = some true := by decide +kernel
example : flag "({x:await});" = some true := by decide +kernel
example : flag "const x=await;" = some true := by decide +kernel
example : flag "<await/>;" = some true := by decide +kernel

example : flag "awaited(x);" = some false := by decide +kernel
example : flag "obj.await;" = some false := by decide +kernel
example : flag "type X=await;" = some false := by decide +kernel
example : flag "let x:await;" = some false := by decide +kernel
example : flag "const await=x;" = some false := by decide +kernel
example : flag "({await:x});" = some false := by decide +kernel
example : flag "({await});" = some false := by decide +kernel
example : flag "function f(){await(x);}" = some false := by decide +kernel
example : flag "x=>await(x);" = some false := by decide +kernel

end Spec.TypeScript.Full.AwaitFlagExamples
