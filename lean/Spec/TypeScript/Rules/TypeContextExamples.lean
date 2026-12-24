import Spec.TypeScript.Eval
import Spec.TypeScript.Rules.Types

namespace Spec.TypeScript.Initial.TypeContextExamples

private def body (kind : FunctionKind) : Context :=
  (Context.root .ts).enter (.functionBody kind)

private def arguments (ctx : Context) (text : String) (allowed : Bool) : Bool :=
  match run typeGrammar (ascii text) 4 .type_arguments ctx 0 with
  | .fail .miss => !allowed
  | .hit _ stop _ => allowed && stop == text.length
  | _ => false

private def starts (ctx : Context) (allowAwait allowYield : Bool) : Bool :=
  arguments ctx "<await>" allowAwait && arguments ctx "<T,await>" allowAwait &&
  arguments ctx "<yield>" allowYield && arguments ctx "<T,yield>" allowYield

example : starts (.root .ts) true true = true := by decide +kernel
example : starts (body .asyncFunction) false true = true := by decide +kernel
example : starts (body .generator) true false = true := by decide +kernel
example : starts (body .asyncGenerator) false false = true := by decide +kernel

private def nested (ctx : Context) : Bool :=
  arguments ctx "<Box<await,yield>>" true &&
    match run typeGrammar (ascii "Box<await,yield>") 3 .type ctx 0 with
    | .hit (.mk outer (.typeReference _ (some ⟨args, [a, b], false⟩))) 16 trace =>
      outer == ⟨0, 16⟩ && args == ⟨4, 15⟩ && a.span == ⟨4, 9⟩ && b.span == ⟨10, 15⟩ &&
        trace.tokens.map Token.kind ==
          [.identifier, .less, .kwAwait, .comma, .kwYield, .greater]
    | _ => false

example : nested (.root .ts) = true := by decide +kernel
example : nested (body .asyncFunction) = true := by decide +kernel
example : nested (body .generator) = true := by decide +kernel
example : nested (body .asyncGenerator) = true := by decide +kernel

end Spec.TypeScript.Initial.TypeContextExamples
