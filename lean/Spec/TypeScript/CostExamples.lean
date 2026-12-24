import Spec.TypeScript.Cost
import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Grammar

namespace Spec.TypeScript.Initial.Cost.Examples

private abbrev Tokens (_ : Rule) := Token
private abbrev Probe := Form Tokens .statement

private def count {α : Type} (text : String) (term : Probe α) : Nat :=
  requests (ascii text) (fun r _ _ => .fail (.pending r)) (fun _ _ _ => 0) (.root .ts) 0 term

private def name : Probe Token := .name .normal .ordinary

example : count "x" name = 1 := by decide +kernel
example : count "x" (.look name ⋄ name) = 2 := by decide +kernel
example : count "x" (.peek .normal ⋄ name) = 2 := by decide +kernel
example : count ";" (.look name ⋄ name) = 1 := by decide +kernel

private def sameLine : Probe Token :=
  .validate (fun _ t => if t.precedingLineBreak then some t.span.start else none) name

private def parse (text : String) (term : Probe Token) : Reply Token :=
  eval (ascii text) (fun r _ _ => .fail (.pending r)) (.root .ts) 0 term

example : width 2 sameLine = 1 := by decide +kernel
example : count "\nx" sameLine = 1 := by decide +kernel
example : count "\nx" (.choice sameLine name) = 1 := by decide +kernel
example : count "\nx" (.choice (.attempt sameLine) name) = 2 := by decide +kernel
example : parse " x" sameLine = parse " x" name := by decide +kernel
example : parse "\nx" (.choice sameLine name) = .fail (.syntaxError 1) := by decide +kernel
example : parse "\nx" (.choice (.attempt sameLine) name) = parse "\nx" name := by decide +kernel

private def statement : Probe Token := .map Prod.fst (name ⋄ .cut (tok .semicolon))

example : count "x" (.choice statement name) = 2 := by decide +kernel
example : count "x" (.choice (.attempt statement) name) = 3 := by decide +kernel
example : count "x/*" (.choice (.attempt statement) name) = 3 := by decide +kernel
example : count "x;" (.choice (.attempt statement) name) = 2 := by decide +kernel

private def pairs : Probe (List (Token × Token)) := .many (tok .comma ⋄ name)

example : count "" pairs = 1 := by decide +kernel
example : count ",x,y" pairs = 5 := by decide +kernel
example : count ",x,y," pairs = 6 := by decide +kernel
example : count ",x,y," (pairs ⋄ tok .comma) = 7 := by decide +kernel
example : count "x" (.many (.peek .normal)) = 1 := by decide +kernel

private def grammar : Grammar Tokens
  | .file => some (.map Prod.snd (.look (.ref .statement) ⋄ .ref .statement))
  | .statement => some (.choice (.attempt statement) name)
  | _ => none

example : runRequests grammar (ascii "x;") 2 .file (.root .ts) 0 = 4 := by decide +kernel
example : runRequests grammar (ascii "x") 2 .file (.root .ts) 0 = 6 := by decide +kernel
example : runRequests grammar (ascii ";") 2 .file (.root .ts) 0 = 2 := by decide +kernel
example : fileRequests grammar (ascii "x;") (.root .ts) 2 = 5 := by decide +kernel
example : fileRequests grammar (ascii "x;y") (.root .ts) 2 = 5 := by decide +kernel
example : fileRequests grammar (ascii "x") (.root .ts) 2 = 7 := by decide +kernel
example : fileRequests grammar (ascii ";") (.root .ts) 2 = 2 := by decide +kernel
example : fileRequests grammar (ascii "x") (.root .ts) 1 = 0 := by decide +kernel

private def fileCost (text : String) : Option (Nat × Nat) :=
  let src := ascii text
  let ctx := Context.root .tsx
  match runFile Initial.grammar src ctx 64 with
  | .fail _ => none
  | .hit _ _ trace => some (trace.tokens.length, fileRequests Initial.grammar src ctx 64)

example : fileCost "x;" = some (3, 21) := by decide +kernel
example : fileCost "(x);" = some (5, 34) := by decide +kernel
example : fileCost "f<A<B>>(x);" = some (12, 45) := by decide +kernel
example : fileCost "<A/>;" = some (6, 35) := by decide +kernel
example : fileCost "<T,>(v:T)=>v;" = some (13, 33) := by decide +kernel

private def afterLoop (tail : String) : Nat :=
  runRequests Full.grammar (ascii tail) 3 .do_while_terminator (.root .ts) 0

example : afterLoop ";" = 1 := by decide +kernel
example : afterLoop "" = 2 := by decide +kernel
example : afterLoop "}" = 3 := by decide +kernel
example : afterLoop "\nx" = 4 := by decide +kernel
example : afterLoop "x" = 5 := by decide +kernel

end Spec.TypeScript.Initial.Cost.Examples
