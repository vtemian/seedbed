import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial.EvalExamples

private abbrev Probe := Form (fun _ => Token) .primary_expression

private def name : Probe Token := .tag ⟨"name", by decide⟩ (.tok .normal .identifier)

private def grammar : Grammar (fun _ => Token)
  | .file => some (.ref .primary_expression)
  | .primary_expression => some name
  | _ => none

private def probe {α : Type} (src : String) (term : Probe α) (mode : Mode := .ts)
    (depth : Nat := 1) : Reply α :=
  eval (ascii src) (run grammar (ascii src) depth) (.root mode) 0 term

private def x : Token := ⟨.identifier, ⟨0, 1⟩, [], .normal, .plain⟩

private def parsed : Reply Token :=
  .hit x 1 ⟨[x], [⟨.primary_expression, "name", 0, 1⟩]⟩

private def afterName (next : Probe Token) : Probe Token :=
  .map Prod.snd (.seq (.ref .primary_expression) next)

private def regex : Probe Token := afterName (.tok .regex .regex)

example : probe "x" (.choice (.tok .normal .identifier) name) =
    .hit x 1 ⟨[x], []⟩ := by decide +kernel

example : probe "x" (.choice (afterName name) name) = parsed := by decide +kernel

example : probe "x/" (.choice regex name) =
    .fail (.lexical ⟨.unterminatedRegex, 1⟩) := by decide +kernel

example : probe "x/" (.choice (.attempt regex) name) = parsed := by decide +kernel

example : probe "x" (.map Prod.snd (.seq (.look name) name)) = parsed := by decide +kernel

example : probe "x/" (.look regex) = .fail .miss := by decide +kernel

example : probe "x" (.choice (afterName (.cut name)) name) =
    .fail (.syntaxError 1) := by decide +kernel

example : probe "x" (.choice (.attempt (afterName (.cut name))) name) = parsed := by decide +kernel

example : probe "" (.tok .normal .eof) = .fail .miss := by decide +kernel

private def matched (t : Token) : Reply Token := .hit t t.span.stop ⟨[t], []⟩

example : probe " \\u0069\\u{66}(" (.name .normal .property) =
    matched ⟨.kwIf, ⟨1, 13⟩, [⟨.space, ⟨0, 1⟩⟩], .normal, ⟨true, true⟩⟩ := by decide +kernel

example : probe "\\u0069f" (.name .normal .ordinary) = .fail .miss := by decide +kernel

example : probe "yield" (.name .normal .ordinary) =
    matched ⟨.kwYield, ⟨0, 5⟩, [], .normal, .plain⟩ := by decide +kernel

example : probe "\\u{61}s" (.name .normal .ordinary) =
    matched ⟨.kwAs, ⟨0, 7⟩, [], .normal, ⟨false, true⟩⟩ := by decide +kernel

example : probe "#if-x/" (.name .jsxTag .property) .tsx =
    matched ⟨.identifier, ⟨0, 5⟩, [], .jsxTag, .plain⟩ := by decide +kernel

example : probe " th\\u0069s/" (.name .jsxTag .property) .tsx =
    .fail (.syntaxError 1) := by decide +kernel

example : probe "  x-\\u{61}=" (.name .jsxTag .property) .tsx =
    .fail (.syntaxError 2) := by decide +kernel

example : probe "#\\u0061/" (.name .jsxTag .property) .tsx =
    .fail (.syntaxError 0) := by decide +kernel

example : probe "\\u0061" (.attempt (.name .jsxTag .property)) .tsx =
    .fail .miss := by decide +kernel

example : probe "\\u0061" (.name .normal .property) .tsx =
    matched ⟨.identifier, ⟨0, 6⟩, [], .normal, ⟨true, false⟩⟩ := by decide +kernel

example : probe "#if" (.name .normal .property) = .fail .miss := by decide +kernel

example : probe "Box<T>" (.name .normal .genericType) =
    matched ⟨.identifier, ⟨0, 3⟩, [], .normal, .plain⟩ := by decide +kernel

example : probe "if<T>" (.name .normal .genericType) =
    matched ⟨.kwIf, ⟨0, 2⟩, [], .normal, .plain⟩ := by decide +kernel

example : probe "number" (.name .normal .genericType) = .fail .miss := by decide +kernel

example : probe "function" (.name .normal .genericType) = .fail .miss := by decide +kernel

example : probe "" (.name .normal .ordinary) = .fail .miss := by decide +kernel

example : probe "x" (.many name) =
    .hit [x] 1 ⟨[x], [⟨.primary_expression, "name", 0, 1⟩]⟩ := by decide +kernel

example : probe "x" (.many .here) = .fail .noProgress := by decide +kernel

example : probe "x" (.choice (.attempt (.ref .type)) name) =
    .fail (.pending .type) := by decide +kernel

example : probe "x" (.choice (.attempt (.ref .primary_expression)) name) .ts 0 =
    .fail .exhausted := by decide +kernel

private def jsx : Probe Token := .tag ⟨"jsx", by decide⟩ (.tok .normal .less)

example : probe "<" jsx .ts = .fail .miss := by decide +kernel

example : probe "<" jsx .tsx =
    .hit ⟨.less, ⟨0, 1⟩, [], .normal, .plain⟩ 1
      ⟨[⟨.less, ⟨0, 1⟩, [], .normal, .plain⟩], [⟨.primary_expression, "jsx", 0, 1⟩]⟩ := by decide +kernel

example : probe "x" (.guard (fun ctx _ => decide (ctx.mode = .ts)) name) .tsx =
    .fail .miss := by decide +kernel

private def last : Token := ⟨.eof, ⟨2, 2⟩, [⟨.space, ⟨1, 2⟩⟩], .normal, .plain⟩

example : runFile grammar (ascii "x ") (.root .ts) 2 =
    .hit (x, last) 2 ⟨[x, last], [⟨.primary_expression, "name", 0, 1⟩]⟩ := by decide +kernel

example : runFile grammar (ascii "x )") (.root .tsx) 2 = .fail (.syntaxError 2) := by decide +kernel

example : runFile grammar (ascii "x/*") (.root .ts) 2 =
    .fail (.lexical ⟨.unterminatedComment, 3⟩) := by decide +kernel

example : runFile grammar [] (.root .ts) 2 = .fail (.syntaxError 0) := by decide +kernel

example : runFile grammar [] (.root .ts) 1 = .fail .exhausted := by decide +kernel

end Spec.TypeScript.Initial.EvalExamples
