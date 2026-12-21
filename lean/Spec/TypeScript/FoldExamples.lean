import Spec.TypeScript.Fold

namespace Spec.TypeScript.Initial.FoldExamples

private abbrev Probe := Form (fun _ => Nat) .primary_expression Nat

private def probe (text : String) (term : Probe) (depth : Nat := 1) : Reply Nat :=
  let src := ascii text
  eval src (run (fun _ => none) src depth) (.root .ts) 0 term

private def width : Probe :=
  .tag ⟨"name", by decide⟩ (.map (fun (t : Token) => t.span.stop - t.span.start) (tok .identifier))

private def subtract (operand : Probe) : Probe :=
  .foldLeft Nat.sub width (.map Prod.snd (tok .minus ⋄ operand))

private def token (kind : TokenKind) (start stop : Nat) : Token :=
  ⟨kind, ⟨start, stop⟩, [], .normal, .plain⟩

private def mark (start stop : Nat) : Mark :=
  ⟨.primary_expression, "name", start, stop⟩

private def singleton : Reply Nat :=
  .hit 5 5 { tokens := [token .identifier 0 5], marks := [mark 0 5] }

example : probe "aaaaa-bb-c" (subtract (.cut width)) =
    .hit 2 10 {
      tokens := [token .identifier 0 5, token .minus 5 6, token .identifier 6 8,
                 token .minus 8 9, token .identifier 9 10]
      marks := [mark 0 5, mark 6 8, mark 9 10] } := by decide +kernel

example : probe "aaaaa" (subtract (.cut width)) = singleton := by decide +kernel
example : probe "" (subtract (.cut width)) = .fail .miss := by decide +kernel
example : probe "-x" (subtract (.cut width)) = .fail .miss := by decide +kernel
example : probe "aaaaa-;" (subtract width) = singleton := by decide +kernel
example : probe "aaaaa-;" (subtract (.cut width)) = .fail (.syntaxError 6) := by decide +kernel
example : probe "aaaaa-bb-" (subtract (.cut width)) = .fail (.syntaxError 9) := by decide +kernel
example : probe "a-/*" (subtract width) =
    .fail (.lexical ⟨.unterminatedComment, 4⟩) := by decide +kernel

example : probe "a" (.foldLeft Nat.sub width .here) = .fail .noProgress := by decide +kernel
example : probe "a-b" (subtract (.ref .expression)) =
    .fail (.pending .expression) := by decide +kernel
example : probe "a-b" (subtract (.ref .expression)) 0 = .fail .exhausted := by decide +kernel

end Spec.TypeScript.Initial.FoldExamples
