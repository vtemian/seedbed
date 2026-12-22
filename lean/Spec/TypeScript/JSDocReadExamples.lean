import Spec.TypeScript.Cost

namespace Spec.TypeScript.Initial.JSDocReadExamples

private abbrev Probe := Form (fun _ => Token) .jsdoc_parameter_type

private def probe {α : Type} (src : String) (term : Probe α) (entry := 0) : Reply α :=
  eval (ascii src) (fun r _ _ => .fail (.pending r)) (.root .ts) 1 (term.jsdoc entry)

private def newline : Trivia := ⟨.lineTerminator, ⟨1, 2⟩⟩
private def star : Token := ⟨.star, ⟨2, 3⟩, [newline], .normal, .plain⟩
private def name : Token := ⟨.identifier, ⟨3, 4⟩, [], .normal, .plain⟩

private def nested : Grammar (fun _ => Token)
  | .jsdoc_parameter_type => some (.map Prod.snd ((tok .identifier) ⋄ .ref .type))
  | .type => some (tok .identifier)
  | _ => none

example : run nested (ascii "T\n*U") 2 .jsdoc_parameter_type (.root .ts) 0 =
    .hit { name with leading := [newline] } 4
      { tokens := [⟨.identifier, ⟨0, 1⟩, [], .normal, .plain⟩, star, name] } := by decide +kernel
example : run nested (ascii "T\n*U") 2 .type (.root .ts) 1 = .fail .miss := by decide +kernel
example : Cost.runRequests nested (ascii "T\n*U") 2 .jsdoc_parameter_type (.root .ts) 0 = 3 := by
  decide +kernel
example : Cost.runRequests nested (ascii "T\n*U") 2 .type (.root .ts) 1 = 1 := by decide +kernel

example : probe "T\n*U" (.peek .normal) =
    .hit { name with leading := [newline] } 1 {} := by decide +kernel
example : probe "T\n*U" (.name .normal .ordinary) =
    .hit { name with leading := [newline] } 4 { tokens := [star, name] } := by decide +kernel
example : probe "T\n*U" (tok .star) 1 = .hit star 3 { tokens := [star] } := by decide +kernel
example : probe "T\n*U" (tok .star) = .fail .miss := by decide +kernel
example : probe "T\n* *U" (tok .identifier) = .fail .miss := by decide +kernel
example : probe "T\n*1" .numberAhead = .hit () 1 {} := by decide +kernel
example : probe "T\n*1__2" .malformedToken = .hit .number 1 {} := by decide +kernel
example : probe "T\n*=" (.tok .typeDelimiter .star) =
    let split := { star with goal := .typeDelimiter }
    .hit split 3 { tokens := [split] } := by decide +kernel

example : ["T\n**", "T\n**=", "T\n*=", "T *", "T\n* *"].all (fun src =>
    match probe src (.peek .normal) with
    | .hit t 1 _ => t.span.start == (if src == "T\n* *" then 4 else 2)
    | _ => false) := by decide +kernel

end Spec.TypeScript.Initial.JSDocReadExamples
