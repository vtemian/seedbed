import Spec.TypeScript.Cost
import Spec.TypeScript.Graph
import Spec.TypeScript.Through

namespace Spec.TypeScript.Initial.ThroughExamples

private abbrev Tokens (_ : Rule) := Token
private abbrev Probe := Form Tokens .statement

private def step : Probe Token := .choice (tok .comma) (tok .semicolon)
private def series (item : Probe Token) := item.through (·.kind == .semicolon)
private def missing : Call Tokens := fun _ _ _ => .fail .exhausted

private def test (text : String) (item : Probe Token := step) :
    Sum Failure (List TokenKind × Nat × Nat × Bool) :=
  let src := ascii text
  let body := series item
  match eval src missing (.root .ts) 0 body with
  | .fail reason => .inl reason
  | .hit xs stop tr =>
    let count := Cost.requests src missing (fun _ _ _ => 0) (.root .ts) 0 body
    .inr (xs.map Token.kind, stop, count, xs == tr.tokens)

example : test ";," = .inr ([.semicolon], 1, 2, true) := by decide +kernel
example : test ", ,;/*" = .inr ([.comma, .comma, .semicolon], 4, 4, true) := by decide +kernel
example : test "" = .inl .miss := by decide +kernel
example : test ",x" = .inl .miss := by decide +kernel
example : test ",x" (.cut step) = .inl (.syntaxError 1) := by decide +kernel
example : test ",x" (.choice step (.ref .statement)) = .inl .exhausted := by decide +kernel
example : test ";" (.peek .normal) = .inl .noProgress := by decide +kernel
example : test ",/*" = .inl (.lexical ⟨.unterminatedComment, 3⟩) := by decide +kernel

example : (match Graph.inspect none [] (series (.tag ⟨"expression", by decide⟩ step)) with
    | .ok info => info.edges.map Graph.Edge.path == [[.through], [.through]]
    | .error _ => false) = true := by decide +kernel

end Spec.TypeScript.Initial.ThroughExamples
