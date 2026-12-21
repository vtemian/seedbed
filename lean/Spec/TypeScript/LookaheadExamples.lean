import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Initial.LookaheadExamples

private abbrev Probe := Form (fun _ => Token) .terminator

private def probe {α : Type} (text : String) (term : Probe α) (depth : Nat := 1) : Reply α :=
  let src := ascii text
  eval src (run (fun _ => none) src depth) (.root .ts) 1 term

private def semi : Probe Token := .tag ⟨"explicit", by decide⟩ (tok .semicolon)

private def pair : Probe (Token × Token) := semi ⋄ .cut (tok .comma)

private def sameLine : Probe Token := .guard (fun _ t => !t.precedingLineBreak) semi

example : probe "x;" (.look semi) = .hit () 1 {} := by decide +kernel
example : probe "x;" (.negative semi) = .fail .miss := by decide +kernel
example : probe "x," (.look semi) = .fail .miss := by decide +kernel
example : probe "x," (.negative semi) = .hit () 1 {} := by decide +kernel
example : probe "x\n;" (.look sameLine) = .fail .miss := by decide +kernel
example : probe "x\n;" (.negative sameLine) = .hit () 1 {} := by decide +kernel

example : probe "x;" pair = .fail (.syntaxError 2) := by decide +kernel
example : probe "x;" (.look pair) = .fail .miss := by decide +kernel
example : probe "x;" (.negative pair) = .hit () 1 {} := by decide +kernel
example : probe "x;" (.look semi ⋄ .negative pair ⋄ semi) =
    let t : Token := ⟨.semicolon, ⟨1, 2⟩, [], .normal, .plain⟩
    .hit ((), (), t) 2 { tokens := [t], marks := [⟨.terminator, "explicit", 1, 2⟩] } := by
  decide +kernel

example : probe "x;/[/" (semi ⋄ .peek .regex) =
    .fail (.lexical ⟨.unterminatedRegex, 2⟩) := by decide +kernel
example : probe "x;/[/" (.look (semi ⋄ .peek .regex)) = .fail .miss := by decide +kernel
example : probe "x;/[/" (.negative (semi ⋄ .peek .regex)) = .hit () 1 {} := by decide +kernel

example : probe "x;" (.look (.ref .statement)) = .fail (.pending .statement) := by decide +kernel
example : probe "x;" (.negative (.ref .statement)) = .fail (.pending .statement) := by decide +kernel
example : probe "x;" (.look (.ref .statement)) 0 = .fail .exhausted := by decide +kernel
example : probe "x;" (.negative (.ref .statement)) 0 = .fail .exhausted := by decide +kernel
example : probe "x;" (.look (.many (.look semi))) = .fail .noProgress := by decide +kernel
example : probe "x;" (.negative (.many (.look semi))) = .fail .noProgress := by decide +kernel

end Spec.TypeScript.Initial.LookaheadExamples
