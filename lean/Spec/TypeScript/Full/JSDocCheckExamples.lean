import Spec.TypeScript.Full.Checks
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JSDocCheckExamples

private def checkType (text : String) (expected : Option (String × Span)) : Bool :=
  let src := Initial.ascii (text ++ ")")
  match Initial.run grammar src 60 .type (.root .tsx) 0 with
  | .hit tree stop _ =>
    let issue := (firstJSDocIssue src .tsx tree).map fun (alt, span) => (alt.val, span)
    stop == text.length && issue == expected
  | .fail _ => false

example : checkType "function(number):void" (some ("documentation_only", ⟨0, 21⟩)) := by decide +kernel
example : checkType "*" (some ("documentation_only", ⟨0, 1⟩)) := by decide +kernel
example : checkType "?" (some ("documentation_only", ⟨0, 1⟩)) := by decide +kernel
example : checkType "?T" (some ("prefix", ⟨0, 2⟩)) := by decide +kernel
example : checkType "T!" (some ("postfix", ⟨0, 2⟩)) := by decide +kernel
example : checkType "F.<T>" (some ("dotted_arguments", ⟨1, 2⟩)) := by decide +kernel

example : checkType "F /*x*/ .<T!>" (some ("dotted_arguments", ⟨8, 9⟩)) := by decide +kernel
example : checkType "T! | *" (some ("postfix", ⟨0, 2⟩)) := by decide +kernel

example : ["[number?]", "F<T>", "function"].all (fun text => checkType text none) := by decide +kernel

end Spec.TypeScript.Full.JSDocCheckExamples
