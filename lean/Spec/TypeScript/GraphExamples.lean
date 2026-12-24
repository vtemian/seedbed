import Spec.TypeScript.Closed
import Spec.TypeScript.Eval
import Spec.TypeScript.Graph

namespace Spec.TypeScript.Initial.GraphExamples

open Graph

private abbrev Tokens (_ : Rule) := Token
private abbrev Primary := Grammar.body Tokens .primary_expression

private def elements : Alternative .file := ⟨"elements", by decide⟩
private def named : Alternative .primary_expression := ⟨"name", by decide⟩
private def integer : Alternative .primary_expression := ⟨"integer", by decide⟩

private def identifier : Primary := .tag named (.name .normal .ordinary)
private def primary : Primary := .choice identifier (.tag integer (.tok .normal .numericLiteral))

private def fileBody : Grammar.body Tokens .file :=
  action elements (fun (_, _, t, _) => t)
    (.seq (.look (.within .expression (.ref .primary_expression)))
      (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal))
        (.seq (.cut (.ref .primary_expression)) (.many (.attempt (.tok .normal .semicolon))))))

private def tokenGrammar : Grammar Tokens
  | .file => some fileBody
  | .primary_expression => some primary
  | _ => none

example : (describe tokenGrammar .file).toOption = some ⟨[elements], [
    ⟨elements, [.look, .scope .expression], .ref .primary_expression⟩,
    ⟨elements, [.guard], .peek .normal⟩,
    ⟨elements, [.cut], .ref .primary_expression⟩,
    ⟨elements, [.many, .attempt], .tok .normal .semicolon⟩]⟩ := by decide +kernel

example : (describe tokenGrammar .primary_expression).toOption = some ⟨[named, integer], [
    ⟨named, [], .name .normal .ordinary⟩,
    ⟨integer, [], .tok .normal .numericLiteral⟩]⟩ := by decide +kernel

private def x : Token := ⟨.identifier, ⟨0, 1⟩, [], .normal, .plain⟩
private def semi : Token := ⟨.semicolon, ⟨1, 2⟩, [], .normal, .plain⟩

example : run tokenGrammar (ascii "x;") 2 .file (.root .ts) 0 =
    .hit x 2 ⟨[x, semi], [⟨.file, "elements", 0, 2⟩, ⟨.primary_expression, "name", 0, 1⟩]⟩ := by
  decide +kernel
example : run tokenGrammar (ascii "x;") 1 .file (.root .ts) 0 = .fail .exhausted := by decide +kernel
example : run tokenGrammar (ascii "\nx") 2 .file (.root .tsx) 0 = .fail .miss := by decide +kernel
example : run tokenGrammar (ascii "+") 2 .file (.root .ts) 0 = .fail .miss := by decide +kernel

private def rejects (body : Primary) : Bool :=
  let g : Grammar Tokens := fun
    | .primary_expression => some body
    | _ => none
  (describe g .primary_expression).toOption.isNone

private def emptyBody : Primary := .map (fun _ => x) .here

example : rejects (.tok .normal .identifier) = true := by decide +kernel
example : rejects (.choice identifier identifier) = true := by decide +kernel
example : rejects (.tag integer identifier) = true := by decide +kernel
example : rejects (.tag named emptyBody) = true := by decide +kernel
example : rejects emptyBody = true := by decide +kernel
example : (inspect none [] (.look identifier)).toOption = none := by decide +kernel
example : (inspect none [] (.look (.within .type identifier))).toOption = none := by decide +kernel

private def fileOnly (r : Rule) : Bool := decide (r = .file)
private def withPrimary (r : Rule) : Bool := fileOnly r || decide (r = .primary_expression)

example : closed tokenGrammar withPrimary = true := by decide +kernel
example : closed tokenGrammar fileOnly = false := by decide +kernel
example : closed tokenGrammar (fun r => decide (r = .primary_expression)) = true := by decide +kernel

private def replaceFile (body : Grammar.body Tokens .file) : Grammar Tokens
  | .file => some body
  | r => tokenGrammar r

private def lookOnly : Grammar Tokens :=
  replaceFile (action elements Prod.snd
    (.seq (.look (.within .expression (.ref .primary_expression))) (.tok .normal .identifier)))

private def attemptOnly : Grammar Tokens :=
  replaceFile (.tag elements (.choice (.tok .normal .identifier) (.attempt (.ref .primary_expression))))

example : closed lookOnly withPrimary = true := by decide +kernel
example : closed lookOnly fileOnly = false := by decide +kernel
example : closed attemptOnly withPrimary = true := by decide +kernel
example : closed attemptOnly fileOnly = false := by decide +kernel

private def missing : Grammar Tokens := replaceFile (.tag elements (.ref .expression))
private def withExpression (r : Rule) : Bool := fileOnly r || decide (r = .expression)

example : closedAt missing withExpression .file = true := by decide +kernel
example : closedAt missing withExpression .expression = false := by decide +kernel
example : closed missing withExpression = false := by decide +kernel
example : closedAt (replaceFile (.tok .normal .identifier)) fileOnly .file = false := by decide +kernel

end Spec.TypeScript.Initial.GraphExamples
